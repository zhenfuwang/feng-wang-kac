import FengWangKac.OrderedInduction
import FengWangKac.PreliminaryRates

/-!
# Proposition 2.6 for all positive orders

Use the Euclidean norm on the tensor indexed by all ordered coordinate
directions. The initial logarithmic estimates have one common bound,
which can be chosen to be the largest of the finitely many input bounds.
The continuity of the normalized squares at time zero is explicit.
-/

noncomputable section
open Real

namespace FengWangKac
open Ordered HigherBernstein

def logDerivativeNorm (k : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  √(orderedSquare k (logDensity f) v)

theorem Ordered.LogBounds.of_tensor {m : ℕ} {A : ℝ} {f : Velocity → ℝ}
    (h : ∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k f v ≤ A * bracket v ^ k) :
    LogBounds m A f := by
  intro I hi hj v
  exact (word_le rfl _ _).trans (h _ hi hj v)

theorem Ordered.LogBounds.tensor {m : ℕ} {A : ℝ} {f : Velocity → ℝ} (h : LogBounds m A f)
    (hA : 0 ≤ A) (k : ℕ) (hk : 0 < k) (hm : k ≤ m) (v : Velocity) :
    logDerivativeNorm k f v ≤ √(3 ^ m) * A * bracket v ^ k := by
  have hv := bracket_pos v
  have hb (I : Fin k → Fin 3) :
      |orderedD I (logDensity f) v| ≤ A * bracket v ^ k := by
    simpa only [List.length_ofFn] using h (List.ofFn I)
      (by simpa using hk) (by simpa using hm) v
  unfold logDerivativeNorm orderedSquare
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _I : Fin k → Fin 3, (A * bracket v ^ k) ^ 2 := by
      refine Finset.sum_le_sum fun I _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb I) 2
    _ = 3 ^ k * (A * bracket v ^ k) ^ 2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := by
      rw [mul_assoc (√(3 ^ m)),mul_pow (√(3 ^ m)),sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (sq_nonneg _)

/-- A common constant for all orders through m, all solutions in the
specified class and all nonnegative times. -/
theorem higher_logarithmic_estimates (a : InitialBounds) {K M A : ℝ} (m : ℕ)
    (hm : 0 < m) (hK : 0 < K) (hM : 0 < M) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u, PreliminaryInputs a K M u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ A * bracket v ^ k) →
      (∀ j, 0 < j → j ≤ m → Ordered.Trace j u) →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ C * bracket v ^ k := by
  obtain ⟨B,hB,α,hα,hu⟩ := PreliminaryInputs.upper_inputs a hK hM
  obtain ⟨l,hl,L,hL,hg⟩ := UpperInputs.gaussian_inputs a hB hα
  obtain ⟨G,hG,hgrad⟩ := log_gradient_of_gaussian a hl hL
  obtain ⟨P,hP,hp⟩ := log_induction m hm hl hL hG hA
  refine ⟨√(3 ^ m) * P,by positivity,?_⟩
  intro u h hj hi ht t hs
  have H := hg u (hu u h)
  have h₁ := hgrad u _ H.initial H.classical.choose_spec H.smooth H.score_trace H.profile
  exact (hp u _ H.classical.choose_spec H.smooth H.profile h₁ ht hj
    (.of_tensor hi) t hs).tensor hP.le

end FengWangKac
