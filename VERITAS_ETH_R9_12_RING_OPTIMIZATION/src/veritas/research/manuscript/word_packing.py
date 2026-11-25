"""Conditional squared-load score at whole-word assignment boundaries."""


def agreement(labels, first, second, word_count):
    if first == second:
        return word_count
    left = labels.get(first)
    right = labels.get(second)
    if left is None or right is None:
        return 1
    return word_count if left == right else 0


def score(edges, rows, columns, word_count, budget):
    total = len(edges) * word_count**2
    for index, (row, column) in enumerate(edges):
        for earlier in range(index):
            budget.tick()
            other_row, other_column = edges[earlier]
            total += 2 * agreement(rows, row, other_row, word_count) * agreement(
                columns, column, other_column, word_count)
    return total


def best_word(candidates, evaluate):
    """Return the first minimum in a nonempty lexicographic word stream."""
    words = iter(candidates)
    best = next(words)
    best_score = evaluate(best)
    for word in words:
        trial = evaluate(word)
        if trial < best_score:
            best, best_score = word, trial
    return best, best_score
