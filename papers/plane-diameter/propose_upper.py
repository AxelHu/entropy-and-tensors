"""Propose signed integer weights for the finite table; no proof claims."""
import json
from diameter import grid, propose

def main():
    for n in range(1, 29):
        m = (n + 1) // 2
        for a in range(m + 1):
            for b in range(a + 1):
                c = m - a - b
                if 0 <= c <= b:
                    print(json.dumps([n, a, b, c, propose(grid(n, m, a, b, c), False)]))

if __name__ == "__main__":
    main()
