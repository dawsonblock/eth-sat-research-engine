"""Manuscript-executor #SAT counting: quantitative-reduction dispatch.

The route follows the sharper quantitative appendix exactly: normalize on
the original n variables; trivial cases and bounded sizes (n<20) answered
directly; unit-only formulas by propagation; otherwise lem:sparsify with
sigma=1/ceil(sqrt(lambda)), lambda=ceil(log2 n), then per-leaf
sparse-checks + greedy-hashes + lem:tensor-sparse-query (the
arbitrary-density branch). The fixed-density equality-tree route is
count_fixed_density. At paper scales the greedy candidate enumeration
exceeds the configured practical allowance and the result is
INCONCLUSIVE; the paper-scale expander/active recursion path is not
validated by bounded finite checks.
"""
import argparse
import json
from pathlib import Path

from .cnf import Formula, count, count_fixed_density, count_manuscript, encode, parse_dimacs
from .resources import Budget,Limits,ResourceLimit


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    for command,help_text in (
            ('count','Count with the original ordered-list reference route'),
            ('count-manuscript','Select the clause network or parity queries using the manuscript density threshold'),
            ('count-optimized','Count with exact distinct-parity-row and unused-variable reductions'),
            ('count-fixed-density','Use the equality-tree fixed-density branch; no complexity qualification'),
            ('count-scaled','Explicit finite experimental CNF recursion; not the source schedule'),
            ('preflight-scaled','Check a candidate split without contracting any tensors')):
        run = sub.add_parser(command, help=help_text)
        src = run.add_mutually_exclusive_group(required=True)
        src.add_argument('--dimacs', type=Path)
        src.add_argument('--clauses-json', type=str,
                         help='JSON literal lists, e.g. "[[1,2],[-1,3]]"')
        run.add_argument('--n', type=int,
                         help='declared variable count for --clauses-json')
        run.add_argument('--max-work', type=int, default=10_000_000)
        run.add_argument('--max-seconds', type=int, default=300)
        if command=='count-fixed-density':
            run.add_argument('--max-density', type=int, help='require at most D clauses per declared variable before normalization', metavar='D')
        if command in ('count-scaled', 'preflight-scaled'):
            for name in ('a','u','radix','active-depth'):
                run.add_argument('--'+name,type=int,required=True)
            run.add_argument('--column-shift', required=True, help='Column label rotation, or auto to check every root rotation')
            run.add_argument('--mode-policy',choices=('full','certified'),required=True)
            run.add_argument('--max-child-calls', type=int, required=command=='preflight-scaled',
                             help='Reserve an upper bound on immediate requests at each split, from one run-wide ceiling')
            run.add_argument('--shrink-divisor', type=int,
                             help='Require child wires <= parent wires / divisor, and strict shrinkage (default 1)')
    args = parser.parse_args(argv)
    try:
        limits = Limits(max_work=args.max_work, max_seconds=args.max_seconds)
        budget = Budget(limits)
        if args.dimacs:
            metered = args.command == 'preflight-scaled' or (
                args.command == 'count-scaled' and args.max_child_calls is not None)
            formula = parse_dimacs(args.dimacs.read_text(), budget if metered else None)
        else:
            parsed=json.loads(args.clauses_json)
            if type(parsed) is not list or any(type(c) is not list for c in parsed):
                raise ValueError('clauses JSON must be a list of literal lists')
            if any(type(literal) is not int for clause in parsed for literal in clause):
                raise ValueError('each literal must be an integer, not a Boolean, float or string')
            clauses=tuple(map(tuple,parsed))
            n=args.n if args.n is not None else max((abs(lit) for clause in clauses for lit in clause),default=0)
            formula=Formula(n,clauses)
        if args.command=='count-optimized':
            from .optimizations import count_optimized
            result=count_optimized(formula,limits=limits)
        elif args.command=='count-manuscript':
            result=count_manuscript(formula, limits=limits)
        elif args.command=='count-fixed-density':
            result=count_fixed_density(formula, limits=limits, max_density=args.max_density)
        elif args.command in ('count-scaled','preflight-scaled'):
            from .experimental import ScaledExperiment,count_scaled_cnf
            from .layout_preflight import SplitPolicy, preflight_scaled
            auto_shift = args.column_shift == 'auto'
            experiment=ScaledExperiment(a=args.a,u=args.u,radix=args.radix,
                active_depth=args.active_depth,column_shift=0 if auto_shift else int(args.column_shift),
                certified_support=args.mode_policy=='certified')
            policy = None
            if args.max_child_calls is not None:
                policy = SplitPolicy(args.max_child_calls, 1 if args.shrink_divisor is None else args.shrink_divisor, auto_shift)
            elif args.shrink_divisor is not None or auto_shift:
                raise ValueError('automatic rotation and shrink controls require --max-child-calls')
            if args.command=='count-scaled':
                result=count_scaled_cnf(formula,experiment=experiment,limits=limits,budget=budget,split_policy=policy)
            else:
                normalized = formula.normalize(budget)
                if not normalized.clauses or () in normalized.clauses:
                    result = dict(status='DIRECT_TRIVIAL_CNF', immediate_child_calls_upper_bound=0)
                else:
                    encoded = encode(normalized, budget)
                    result = preflight_scaled(encoded.network, precision=encoded.precision, experiment=experiment,
                                              policy=policy, budget=budget)
        else:result=count(formula,limits=limits)
    except ResourceLimit as exc:
        if args.command != 'preflight-scaled':
            parser.error(str(exc))
        result = dict(status='INCONCLUSIVE_RESOURCE_LIMIT', reason=str(exc), ledger=budget.report())
    except (ValueError,TypeError,OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, default=str))


if __name__ == '__main__':
    main()
