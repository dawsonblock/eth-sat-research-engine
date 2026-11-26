import ModeCount.DIMACSBody

namespace ModeCount.DIMACSText
open DIMACSBody

inductive Line where
  | header (vars clauses : ℕ)
  | data (tokens : List ℤ)
  deriving DecidableEq, Repr

/-- Signed ASCII decimal spelling. Python's additional integer spellings are
outside this text-level model. A leading plus must precede decimal digits. -/
def decimal (s : String) : Option ℤ :=
  if s.startsWith "+" then (s.drop 1).copy.toNat?.map Int.ofNat else s.toInt?

def lexLine (raw : String) : Option (Option Line) := do
  let line := raw.trimAscii.toString
  if line.isEmpty || line.startsWith "c" then return none
  match (line.splitToList Char.isWhitespace).filter (fun t => !t.isEmpty) with
  | ["p","cnf",n,k] =>
    let nv ← (← decimal n).toNat?
    let nc ← (← decimal k).toNat?
    return some (.header nv nc)
  | words => return some (.data (← words.mapM decimal))

def lines (text : String) : Option (List Line) :=
  ((text.replace "\r\n" "\n" |>.replace "\r" "\n").splitOn "\n" |>.mapM lexLine).map List.reduceOption

def body : List Line → Option (List ℤ)
  | [] => some []
  | .header _ _ :: _ => none
  | .data xs :: rest => (body rest).map (xs ++ ·)

theorem body_iff (ls : List Line) (tokens : List ℤ) :
    body ls=some tokens ↔ ∃ chunks : List (List ℤ), ls=chunks.map Line.data ∧ tokens=chunks.flatten := by
  induction ls generalizing tokens with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],rfl,rfl⟩
    · rintro ⟨chunks,h,rfl⟩
      cases chunks <;> simp_all [body]
  | cons l rest ih =>
    cases l with
    | header n k =>
      constructor
      · simp [body]
      · rintro ⟨chunks,h,_⟩; cases chunks <;> simp at h
    | data xs =>
      constructor
      · intro h
        cases eq : body rest with
        | none => simp [body,eq] at h
        | some ys =>
          obtain ⟨chunks,rfl,rfl⟩ := (ih ys).mp eq
          simp [body,eq] at h
          exact ⟨xs::chunks,rfl,h.symm⟩
      · rintro ⟨chunks,h,rfl⟩
        cases chunks with
        | nil => cases h
        | cons first tail =>
          simp only [List.map_cons,List.cons.injEq,Line.data.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [body,(ih _).mpr ⟨tail,rfl,rfl⟩]

def read (text : String) : Option (ℕ × List (List ℤ)) := do
  let .header n k :: rest ← lines text | none
  let tokens ← body rest
  return (n, ← scan n k [] tokens)

/-- Declarative file grammar. After a single header, concatenate clause tokens
across physical lines. Require each clause to end in zero, every literal to
lie in the declared range, and the header's clause count to agree. -/
def denotes (text : String) (n : ℕ) (rows : List (List ℤ)) : Prop :=
  ∃ chunks : List (List ℤ), lines text=some (.header n rows.length :: chunks.map Line.data) ∧
    encode rows=chunks.flatten ∧ valid n rows

theorem read_iff (text : String) (n : ℕ) (rows : List (List ℤ)) :
    read text=some (n,rows) ↔ denotes text n rows := by
  constructor
  · intro h
    cases parse : lines text with
    | none => simp [read,parse] at h
    | some ls =>
      cases ls with
      | nil => simp [read,parse] at h
      | cons l rest =>
        cases l with
        | data ts => simp [read,parse] at h
        | header nv count =>
          cases b : body rest with
          | none => simp [read,parse,b] at h
          | some ts =>
            cases s : scan nv count [] ts with
            | none => simp [read,parse,b,s] at h
            | some decoded =>
              simp [read,parse,b,s] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨rfl,legal,bodyEq⟩ := (parse_iff _ _ _ _).mp s
              obtain ⟨chunks,rfl,flat⟩ := (body_iff _ _).mp b
              exact ⟨chunks,parse,bodyEq.trans flat,legal⟩
  · rintro ⟨chunks,h,enc,ok⟩
    simp [read,h,(body_iff _ _).mpr ⟨chunks,rfl,rfl⟩,←enc,complete _ _ ok]

end ModeCount.DIMACSText
