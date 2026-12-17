/* Énumération des configurations courtes de Inv qui s'arrêtent (12 décembre, Opus). Lit compteurs.txt (une chaîne par
   ligne : le ruban à droite de la tête, compteur sans les zéros) et contextes.txt (une chaîne par ligne : 0^n w), simule
   la vraie machine depuis « mur 111, tête en A sur un 0 », au plus MAXP pas, et écrit chaque arrêt (indices, pas).
   Usage : ./arrets compteurs.txt contextes.txt MAXP DEBUT PAS_ENTRE > sortie */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TAILLE 16384
static const int ECR[12] = {1,1, 0,1, 1,1, 0,1, 1,0, 0,0};
static const int DEP[12] = {1,1, 1,1, -1,-1, -1,1, 1,1, 0,-1};
static const int SUI[12] = {1,5, 2,3, 2,0, 4,4, 0,1, -1,2};
static char *lignes(const char *f, int *n) {
  FILE *fp = fopen(f, "r"); if (!fp) { perror(f); exit(1); }
  fseek(fp, 0, SEEK_END); long t = ftell(fp); rewind(fp);
  char *b = malloc(t + 1); fread(b, 1, t, fp); b[t] = 0; fclose(fp);
  *n = 0; for (long i = 0; i < t; i++) if (b[i] == '\n') { b[i] = 0; (*n)++; }
  return b;
}
int main(int argc, char **argv) {
  int nc, nx; char *C = lignes(argv[1], &nc), *X = lignes(argv[2], &nx);
  long maxp = atol(argv[3]); int debut = atoi(argv[4]), saut = atoi(argv[5]);
  char **pc = malloc(nc * sizeof(char*)), **px = malloc(nx * sizeof(char*));
  char *p = C; for (int i = 0; i < nc; i++) { pc[i] = p; p += strlen(p) + 1; }
  p = X; for (int i = 0; i < nx; i++) { px[i] = p; p += strlen(p) + 1; }
  static unsigned char T[TAILLE];
  long total = 0, arrets = 0;
  for (int i = debut; i < nc; i += saut) {
    int lc = strlen(pc[i]);
    for (int k = 0; k < nx; k++) {
      memset(T, 0, TAILLE);
      int h = TAILLE / 2;
      T[h-1] = T[h-2] = T[h-3] = 1;
      for (int a = 0; a < lc; a++) T[h+1+a] = pc[i][a] - '0';
      int lx = strlen(px[k]);
      for (int a = 0; a < lx; a++) T[h+1+lc+a] = px[k][a] - '0';
      int e = 0; long s;
      for (s = 1; s <= maxp; s++) {
        int r = 2*e + T[h];
        if (SUI[r] < 0) { printf("%d\t%d\t%ld\n", i, k, s); arrets++; break; }
        T[h] = ECR[r]; h += DEP[r]; e = SUI[r];
        if (h < 1 || h >= TAILLE - 1) { printf("BORD %d %d\n", i, k); break; }
      }
      total++;
    }
  }
  fprintf(stderr, "configurations %ld, arrêts %ld\n", total, arrets);
  return 0;
}
