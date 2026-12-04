/* Exact feasibility search for two disjoint induced bipartite blocks on a
   weighted template. Input per graph: k, edge count, cap, k weights, edges.
   Output: an assignment exceeding cap, or exhaustive certification of cap.
   Labels 0/1 and 2/3 are the two blocks' bipartition sides, 4 is omitted. */
extern int scanf(const char *, ...);
extern int printf(const char *, ...);
extern int fflush(void *);

enum { MAX_VERTICES = 64, OMIT = 4 };
static int size, labels[MAX_VERTICES], witness[MAX_VERTICES];
static long long weight[MAX_VERTICES], edge[MAX_VERTICES][MAX_VERTICES];
static long long cap, nodes, certificate;

static int available(int color, int used) {
    if (color == OMIT || (used & (1 << color))) return 1;
    /* Interchange the two blocks or swap sides in a block not yet named. */
    if (color == 0) return used == 0;
    if (color == 1) return used & 1;
    if (color == 2) return used & 1;
    return used & 4;
}

static int search(int depth, int used, long long value) {
    ++nodes;
    if (depth == size) {
        if (value <= cap) return 0;
        certificate = value;
        for (int i = 0; i < size; ++i) witness[i] = labels[i];
        return 1;
    }

    /* For each unassigned vertex, find all labels consistent with assigned
       neighbors and the retained contribution from those neighbors. */
    int domain[MAX_VERTICES];
    long long gain[MAX_VERTICES][5], best[MAX_VERTICES];
    long long upper = value;
    for (int v = depth; v < size; ++v) {
        domain[v] = 31;
        best[v] = 0;
        for (int c = 0; c <= OMIT; ++c) gain[v][c] = 0;
        for (int u = 0; u < depth; ++u) {
            if (!edge[u][v] || labels[u] == OMIT) continue;
            domain[v] &= ~(1 << labels[u]);
            gain[v][labels[u] ^ 1] += edge[u][v];
        }
        for (int c = 0; c < OMIT; ++c)
            if ((domain[v] & (1 << c)) && gain[v][c] > best[v]) best[v] = gain[v][c];
        upper += best[v];
    }

    /* Every remaining edge can contribute at most its weight, and only
       when its endpoints can receive partner labels. */
    for (int u = depth; u < size; ++u) {
        int partner = ((domain[u] & 5) << 1) | ((domain[u] & 10) >> 1);
        for (int v = u + 1; v < size; ++v)
            if (partner & domain[v]) upper += edge[u][v];
    }
    if (upper <= cap) return 0;

    /* Tighten the bound using an edge matching among unassigned vertices.
       Each selected pair shares its two unary maxima and its edge weight. */
    unsigned long long matched = 0;
    for (int u = depth; u < size; ++u) {
        if (matched & (1ULL << u)) continue;
        int vbest = -1;
        for (int v = u + 1; v < size; ++v)
            if (!(matched & (1ULL << v)) && edge[u][v] &&
                (vbest < 0 || edge[u][v] > edge[u][vbest])) vbest = v;
        if (vbest < 0) continue;
        int v = vbest;
        int partner = ((domain[u] & 5) << 1) | ((domain[u] & 10) >> 1);
        long long loose = best[u] + best[v] + ((partner & domain[v]) ? edge[u][v] : 0);
        long long tight = 0;
        for (int a = 0; a <= OMIT; ++a) {
            if (!(domain[u] & (1 << a))) continue;
            for (int b = 0; b <= OMIT; ++b) {
                if (!(domain[v] & (1 << b)) || (a == b && a != OMIT)) continue;
                long long score = gain[u][a] + gain[v][b];
                if (a != OMIT && b == (a ^ 1)) score += edge[u][v];
                if (score > tight) tight = score;
            }
        }
        upper -= loose - tight;
        matched |= (1ULL << u) | (1ULL << v);
    }
    if (upper <= cap) return 0;

    int choices = domain[depth];
    while (choices) {
        int pick = -1;
        for (int c = 0; c <= OMIT; ++c)
            if ((choices & (1 << c)) && available(c, used) &&
                (pick < 0 || gain[depth][c] > gain[depth][pick])) pick = c;
        if (pick < 0) break;
        choices &= ~(1 << pick);
        labels[depth] = pick;
        if (search(depth + 1, used | (pick == OMIT ? 0 : 1 << pick),
                   value + gain[depth][pick])) return 1;
    }
    return 0;
}

int main(void) {
    int edges;
    while (scanf("%d%d%lld", &size, &edges, &cap) == 3) {
        if (size < 1 || size > MAX_VERTICES) return 1;
        for (int i = 0; i < size; ++i) {
            if (scanf("%lld", &weight[i]) != 1) return 1;
            for (int j = 0; j < size; ++j) edge[i][j] = 0;
        }
        for (int i = 0; i < edges; ++i) {
            int u, v;
            if (scanf("%d%d", &u, &v) != 2 || u < 0 || v < 0 ||
                u >= size || v >= size || u == v) return 1;
            edge[u][v] = edge[v][u] = weight[u] * weight[v];
        }
        nodes = 0;
        certificate = 0;
        int found = search(0, 0, 0);
        printf("%d %lld %lld", found, nodes, certificate);
        if (found)
            for (int i = 0; i < size; ++i) printf(" %d", witness[i]);
        printf("\n");
        fflush(0);
    }
    return 0;
}
