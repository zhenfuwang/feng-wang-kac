import FengWangKac.SharpLowerRemoval
import FengWangKac.SharpRosenthal

/-! # Uniform moments of the normalized sum of a bounded degenerate kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}

def offTest (K : Velocity × Velocity → ℝ) (V : Configuration n) :=
  offDiagonal K V / (n:ℝ)

def offScale (r : ℕ) (B : ℝ) :=
  4^(2*r) * (3 * momentScale r ^ 2) * (B^r + B^r*B)

theorem off_algebra (hn : 1 ≤ (n:ℝ)) (hr : 2 ≤ r) (hB : 1 ≤ B) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ B) :
    4^(2*r) * (3 * momentScale r ^ 2 *
        (((n:ℝ)^2*z)^r + (B*n)^r * ((n:ℝ)^2*z))) ≤
      offScale r B * (n:ℝ)^(2*r) := by
  have hp := zero_le_one.trans hB
  have h₁ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hz)
    (mul_le_mul_of_nonneg_left hz' (sq_nonneg (n:ℝ))) r
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz' (sq_nonneg (n:ℝ))) (by positivity : 0 ≤ (B*n)^r)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (show r+2 ≤ 2*r by omega))
    (by positivity : 0 ≤ B^r * B)
  rw [pow_add] at h₃
  rw [mul_pow B] at h₂
  have h₄ : ((n:ℝ)^2*z)^r + (B:ℝ)^r * (n:ℝ)^r * ((n:ℝ)^2*z) ≤
      (B^r + B^r * B) * (n:ℝ)^(2*r) := by
    simp only [mul_pow] at h₁ ⊢
    rw [pow_mul] at h₃ ⊢
    linarith only [h₁,h₂,h₃]
  rw [mul_pow B,← mul_assoc,offScale,mul_assoc (_ * _) _ ((n:ℝ)^(2*r))]
  exact mul_le_mul_of_nonneg_left h₄ (by positivity)

theorem off_moment (μ : Measure Velocity) [IsProbabilityMeasure μ] (hn : 0 < n) (hr : 2 ≤ r)
    (hk : Test K) (hs : ∀ x y, K (x,y) = K (y,x)) (h₀ : ∀ x, (∫ y, K (x,y) ∂μ) = 0)
    (hB : 1 ≤ B) (hb : ∀ z, K z ^ 2 ≤ B) :
    Ghost.Moment (law μ n) r (fun V => offTest K V ^ 2) (1 + offScale r B) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hp := zero_le_one.trans hB
  have hv (x) : rowVariance μ K x ≤ B :=
    (integral_mono (((row hk x).pow 2).integ μ) (integrable_const B)
      (fun _ => hb _)).trans_eq (by simp)
  have hu : variance μ K ≤ B :=
    (integral_mono ((rowVariance_test hk μ).integ μ) (integrable_const B) hv).trans_eq (by simp)
  have ha := le_mul_of_one_le_right hp hn'
  have hh := decouple hk (split_moment hn (by omega : 0 < r) hk hs h₀ (hB.trans ha)
    (fun z => (hb z).trans ha) (ae_of_all μ fun x => by
      rw [mul_div_cancel_right₀ _ hn₀.ne']; exact hv x))
  have hi := offDiagonal_test (m := n) hk
  have hA : 1 ≤ 1 + offScale r B := le_add_of_nonneg_right (by unfold offScale; positivity)
  refine ⟨zero_le_one.trans hA,ae_of_all _ fun _ => sq_nonneg _,
    ((hi.meas.div_const _).pow_const 2).aemeasurable,?_,?_⟩
  · simp_rw [offTest,← pow_mul,div_pow]
    exact ((hi.pow _).integ _).div_const _
  simp_rw [offTest,← pow_mul,div_pow]
  rw [integral_div,div_le_iff₀ (by positivity : 0 < (n:ℝ)^(2*r))]
  simp_rw [(even_two_mul r).pow_abs] at hh
  exact (hh.trans (off_algebra hn' hr hB (variance_nonneg _ _) hu)).trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ hA (by omega))) (by positivity))

end FengWangKac.Sharp.Lower
