// Decide whether a graph admits an independent set of a specified size.
// The input is produced by e8_pair.py --residual. No time or node cutoff.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int capacity = 1024;
using Set = std::bitset<capacity>;
using Graph = std::vector<Set>;
std::uint64_t nodes = 0;
int n;

int first(const Set &s) {
    for (int i = 0; i < n; ++i)
        if (s[i]) return i;
    return n;
}

// Partition into cliques. An independent set takes at most one vertex per part.
int clique_bound(const Graph &g, Set left) {
    int count = 0;
    for (int i = 0; i < n; ++i) {
        if (!left[i]) continue;
        ++count;
        left.reset(i);
        Set common = left & g[i];
        while (common.any()) {
            int pick = -1, high = -capacity-1;
            for (int j = i+1; j < n; ++j) {
                if (!common[j]) continue;
                int score = (capacity+1)*int((g[j] & common).count())
                            - int((g[j] & left).count());
                if (score > high) {
                    high = score;
                    pick = j;
                }
            }
            left.reset(pick);
            common &= g[pick];
        }
    }
    return count;
}

bool feasible(Graph g, Set live, int need) {
    ++nodes;
    int pivot;
    while (true) {
        if (need <= 0) return true;
        if (int(live.count()) < need) return false;
        int high = -1;
        pivot = -1;
        bool changed = false;
        for (int i = 0; i < n; ++i) {
            if (!live[i]) continue;
            Set neighbors = g[i] & live;
            const int d = int(neighbors.count());
            if (d <= 1) {
                // There is an optimum containing i.
                live.reset(i);
                live &= ~neighbors;
                --need;
                changed = true;
                continue;
            }
            if (d == 2) {
                int a = first(neighbors);
                neighbors.reset(a);
                int b = first(neighbors);
                live.reset(a);
                live.reset(b);
                --need;
                if (g[a][b]) {
                    live.reset(i);
                } else {
                    // Fold the triple. Choosing the replacement means
                    // choosing a,b. Omitting it means choosing i.
                    g[i] = (g[a] | g[b]) & live;
                    g[i].reset(i);
                    for (int k = 0; k < n; ++k)
                        if (g[i][k]) g[k].set(i);
                }
                changed = true;
                continue;
            }
            if (d <= 5) {
                // Closed neighborhood of i is contained in that of j.
                for (int j = 0; j < n; ++j)
                    if (neighbors[j] && (neighbors & ~g[j]).count() == 1) {
                        live.reset(j);
                        changed = true;
                    }
            }
            if (d > high) {
                high = d;
                pivot = i;
            }
        }
        if (!changed) break;
    }
    if (clique_bound(g, live) < need) return false;
    live.reset(pivot);
    return feasible(g, live & ~g[pivot], need-1) ||
           feasible(std::move(g), live, need);
}
}  // namespace

int main() {
    int edges, target;
    if (!(std::cin >> n >> edges >> target) || n != 992 || edges != 4470 ||
        target != 563) return 2;
    Graph g(n);
    Set active;
    for (int i = 0; i < n; ++i) active.set(i);
    for (int i = 0; i < edges; ++i) {
        int a, b;
        if (!(std::cin >> a >> b) || a < 0 || a >= b || b >= n || g[a][b])
            return 2;
        g[a].set(b);
        g[b].set(a);
    }
    std::string extra;
    if (std::cin >> extra) return 2;
    if (feasible(std::move(g), active, target)) {
        std::cerr << "A larger extension exists.\n";
        return 1;
    }
    std::cout << "No independent 563-set in the residual graph. "
              << nodes << " search nodes.\n";
}
