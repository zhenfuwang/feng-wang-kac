import FengWangKac.BoltzmannHSExSeries

/-! # Increment and product inequalities for truncated exponentials -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

theorem term_cross (hx : 0 ≤ x) (h : x ≤ y) (hk : k ≤ N) :
    term k y * term N x ≤ term k x * term N y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hn : 0 ≤ y := hx.trans h
  unfold term
  rw [pow_add,pow_add]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h j)
    (show 0 ≤ x^k * y^k / k.factorial / (k+j).factorial by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem poly_cross (hx : 0 ≤ x) (h : x ≤ y) (N : ℕ) :
    poly N y * term N x ≤ poly N x * term N y := by
  unfold poly
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun _ hk => term_cross hx h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The ratio of shifted to unshifted weights is nonincreasing. -/
theorem poly_increment (hd : 0 ≤ d) (hx : 0 ≤ x) (h : x ≤ y) (N : ℕ) :
    poly N (y+d) * poly N x ≤ poly N (x+d) * poly N y := by
  let F (s : ℝ) := poly N (s+d) / poly N s
  let G (s : ℝ) := (poly N (s+d) * term N s - poly N s * term N (s+d)) / (poly N s)^2
  have hh (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F (G s) s := by
    have h' := (poly_derivative N (s+d)).comp s ((hasDerivAt_id' s).add_const d)
    have h'' := h'.div (poly_derivative N s) (poly_pos hs N).ne'
    convert h'' using 1
    simp only [Function.comp_apply]
    unfold G
    ring
  have hm : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (hh s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hh s (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (poly_cross (interior_subset hs) (le_add_of_nonneg_right hd) _))
      (sq_nonneg _)
  exact (div_le_div_iff₀ (poly_pos (hx.trans h) N) (poly_pos hx N)).mp
    (hm hx (hx.trans h) h)

theorem poly_add (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℕ) :
    poly N (x+y) ≤ poly N x * poly N y := by
  simpa [poly_at_zero,mul_comm] using poly_increment hy le_rfl hx N

theorem poly_half (hy : 0 ≤ y) (h : y ≤ x) (N : ℕ) :
    (poly N (x+y/2))^2 ≤ (poly N x)^2 * poly N y := by
  have hx := hy.trans h
  have h₁ := poly_add hx (div_nonneg hy zero_le_two) N
  have h₂ := poly_increment (div_nonneg hy zero_le_two) (div_nonneg hy zero_le_two) ((half_le_self hy).trans h) N
  rw [add_halves] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (poly_pos (add_nonneg hx (div_nonneg hy zero_le_two)) N).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (poly_pos hx N).le
  linarith only [h₃,h₄]

end FengWangKac.Boltzmann.Continuation.Exponential
