module

public import KUnitProphet.IID.Evaluation

/-! # Exhaustion of all rows of the coverage certificate -/

public section

namespace KUnitProphet.IID

private theorem within {a b : Nat} (h : batch a b = true) (n : Nat)
    (lo : a ≤ n) (hi : n < a+b) : check n = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : n = a+b
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private def FromRow (a : Nat) := ∀ n, a ≤ n → n ≤ 150 → check n = true

private theorem extend {a b : Nat} (h : batch a b = true)
    (tail : FromRow (a+b)) : FromRow a := by
  intro n lo hi
  by_cases he : n < a+b
  · exact within h n lo he
  · exact tail n (by omega) hi

/-- Every finite-horizon grid and the common implicit grid pass. -/
theorem checks : ∀ n, 2 ≤ n → n ≤ 150 → check n = true := by
  obtain ⟨h2, h22, h32, h40, h47,
    h53, h59, h64, h69, h74, h78, h82,
    h86, h90, h94, h97, h100, h103, h106, h109, h112, h115, h118,
    h121, h124, h127, h130, h133, h136, h139, h142, h145, h148, h150⟩ := verified
  apply extend h2
  apply extend h22
  apply extend h32
  apply extend h40
  apply extend h47
  apply extend h53
  apply extend h59
  apply extend h64
  apply extend h69
  apply extend h74
  apply extend h78
  apply extend h82
  apply extend h86
  apply extend h90
  apply extend h94
  apply extend h97
  apply extend h100
  apply extend h103
  apply extend h106
  apply extend h109
  apply extend h112
  apply extend h115
  apply extend h118
  apply extend h121
  apply extend h124
  apply extend h127
  apply extend h130
  apply extend h133
  apply extend h136
  apply extend h139
  apply extend h142
  apply extend h145
  apply extend h148
  apply extend h150
  intro n lo hi
  omega

end KUnitProphet.IID
