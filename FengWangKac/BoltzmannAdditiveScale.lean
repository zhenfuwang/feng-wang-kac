import FengWangKac.BoltzmannProductTilt

/-! # Choice of an exponential scale independent of the number of samples -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

def additiveScale (a A : ℝ) := min (a/16) (1 / (64*(1 + A/a + curvature a A)))

theorem additiveScale_pos (ha : 0 < a) (hA : 0 ≤ A) : 0 < additiveScale a A := by
  unfold additiveScale curvature
  positivity

theorem tilt_size (hN : 2 ≤ N) (ht : 0 ≤ t) :
    0 ≤ tilt N t ∧ tilt N t * N ≤ 8*t := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) - 1 := by linarith
  unfold tilt
  refine ⟨by positivity,?_⟩
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right h ht]

theorem small_tilt_rate (hM : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hn : B*N ≤ 8*t) (ht : t ≤ 1/(64*(1+C+D))) :
    4*(2*(B*C + N*B^2*D))*N ≤ 1 := by
  have hp : 0 < 64*(1+C+D) := by positivity
  have hh := (le_div_iff₀ hp).mp ht
  have hk := mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+C+D by positivity)
  have h₀ : 0 ≤ B*N := by positivity
  have h₁ : B*N ≤ 1 := by
    linarith only [hk,hh,mul_nonneg h₀ hM,mul_nonneg h₀ hD]
  have hs : (B*N)^2 ≤ B*N := by nlinarith only [h₀,h₁]
  linarith only [hk,hh,h₀,mul_le_mul_of_nonneg_right hs hD]

theorem additive_scale (ha : 0 < a) (hA : 0 ≤ A) (hN : 2 ≤ N) :
    let b := tilt N (additiveScale a A)
    0 ≤ b ∧ b*N ≤ a/2 ∧ 0 ≤ tiltRate N b a A ∧ 4*(2*tiltRate N b a A)*N ≤ 1 := by
  intro b
  obtain ⟨hb,hb'⟩ := tilt_size hN (additiveScale_pos ha hA).le
  have hD : 0 ≤ curvature a A := by unfold curvature; positivity
  have hM : 0 ≤ A/a := by positivity
  have ht : additiveScale a A ≤ a/16 := min_le_left _ _
  refine ⟨hb,show tilt N (additiveScale a A)*N ≤ a/2 by linarith only [hb',ht],?_,?_⟩
  · unfold tiltRate b; positivity
  · exact small_tilt_rate hM hD hb hb' (min_le_right _ _)

theorem spin_square (ht : 0 ≤ t) (he : 4*t*n ≤ 1) :
    avg (fun x : Mask n => exp (t * spin x ^ 2)) ≤ exp (1/2) := by
  have hh : (∑ _i : Fin n, (1:ℝ)^2) = n := by simp
  have h := sign_square_sum (fun _ : Fin n => (1:ℝ)) univ ht (by rw [hh]; exact he)
  simp only [mul_one,hh] at h
  exact h.trans (exp_le_exp.mpr (by linarith only [he]))

end FengWangKac.Boltzmann.Sums
