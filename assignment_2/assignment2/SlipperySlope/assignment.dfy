module Predef {
    // No contents for this question
}

abstract module Assignment refines Predef {
  type T(!new, ==)

  predicate lte(a: T, b: T)

  ghost predicate reflexive(lte: (T, T) -> bool)
  { forall a :: lte(a, a) }

  ghost predicate transitive(lte: (T, T) -> bool)
  { forall a, b, c :: lte(a, b) && lte(b, c) ==> lte(a, c) }

  ghost predicate antisymmetric(lte: (T, T) -> bool)
  { forall a, b :: lte(a, b) && lte(b, a) ==> a == b }
  
  ghost predicate inDomain(M: nat, N: nat, i: int, j: int) 
  { 0 <= i <= M && 0 <= j <= N }

  // F is nondecreasing in its first and in its second argument
  ghost predicate monotonic(F: (int, int) -> T, lte: (T, T) -> bool, M: nat, N: nat)
  {
    (forall i, i', j :: 0 <= i <= i' <= M && 0 <= j <= N ==> lte(F(i, j), F(i', j)))
  &&
    (forall i, j, j' :: 0 <= i <= M && 0 <= j <= j' <= N ==> lte(F(i, j), F(i, j')))
  }

  method Search(F: (int, int) -> T, M: nat, N: nat, key: T)
      returns (m: nat, n: nat, ghost steps: nat)
    requires reflexive(lte) && transitive(lte) && antisymmetric(lte)
    requires monotonic(F, lte, M, N)
    requires exists i, j :: inDomain(M, N, i, j) && F(i, j) == key
    ensures inDomain(M, N, m, n)
    ensures F(m, n) == key
    ensures steps <= M + N + 1
} 