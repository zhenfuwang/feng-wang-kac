import FengWangKac.LocalLandauFiniteProfile
import FengWangKac.PolynomialRadial

/-!
# Local Gaussian propagation before mass conservation

A classical solution bounded in L¹ and L∞ on finite time intervals
has uniformly bounded diffusion there. The Gaussian barrier therefore
applies before identifying the mass at positive times.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

def LocallyBoundedLandau (f : ℝ → Velocity → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ K : ℝ, ∀ t, 0 < t → t ≤ T →
    Integrable (f t) ∧ (∫ v, f t v) ≤ K ∧ ∀ v, f t v ≤ K

namespace MomentCoefficient

theorem bounded_mass_upper {g : Velocity → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hi : Integrable g) (hn : ∀ v, 0 ≤ g v) (hm : (∫ v, g v) ≤ K)
    (hb : ∀ v, g v ≤ K) (v p : Velocity) :
    landauQuadratic g v p ≤ (10 * K + upper K) * ‖p‖^2 := by
  let m := ∫ v, g v
  have h₀ : 0 ≤ m := integral_nonneg hn
  rcases h₀.eq_or_lt with he | hpos
  · have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
    have hz' : landauQuadratic g v p = 0 := by
      unfold landauQuadratic
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with x hx
      simp [show g x = 0 from hx]
    rw [hz']
    have := upper_pos hK
    positivity
  have hu : (∫ x, g x / m) = 1 := by rw [integral_div]; exact div_self hpos.ne'
  have h := (estimates (div_nonneg hK hpos.le) (fun x => div_nonneg (hn x) hpos.le)
    hu (fun x => div_le_div_of_nonneg_right (hb x) hpos.le) v p).1
  unfold landauQuadratic at h ⊢
  simp_rw [← mul_div_assoc] at h
  rw [integral_div] at h
  refine ((div_le_iff₀ hpos).mp h).trans ?_
  have ht : upper (K / m) * m ≤ 10 * K + upper K := by
    unfold upper
    rw [show 10 * (1 + K / m * (∫ z, fluxSingularity z)) * m =
      10 * (m + K * (∫ z, fluxSingularity z)) by field_simp]
    change m ≤ K at hm
    linarith only [hm]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

end MomentCoefficient

open MomentGrowth

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {a : InitialBounds}

theorem IsClassicalLandauSolution.local_upper_of_control
    (h : IsClassicalLandauSolution f σ) (hi : InitialControl a (f 0))
    (hb : LocallyBoundedLandau f) : LocalGaussianUpper f := by
  intro T hT
  obtain ⟨M,hm⟩ := hb (T+1) (by linarith)
  let K := max M a.L₀
  have hL := a.gaussian_pos
  have hK : 0 < K := hL.trans_le (le_max_right _ _)
  have ht' {t : ℝ} (ht : t ≤ T) := ht.trans (le_add_of_nonneg_right (zero_le_one' ℝ))
  have hb' (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (v : Velocity) : f t v ≤ K := by
    rcases ht.eq_or_lt with rfl | ht
    · refine (hi.gaussian v).trans ((mul_le_of_le_one_right hL.le ?_).trans (le_max_right _ _))
      exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hL.le)
    · exact ((hm t ht (ht' htT)).2.2 v).trans (le_max_left _ _)
  let C := 10 * K + MomentCoefficient.upper K
  have hC : 0 < C := add_pos (by positivity) (MomentCoefficient.upper_pos hK.le)
  have hc (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (v p : Velocity) :
      frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2 := by
    rw [h.factor t ht]
    obtain ⟨hi',hm',_⟩ := hm t ht (ht' htT)
    exact MomentCoefficient.bounded_mass_upper hK.le hi' (h.nonneg t ht.le)
      (hm'.trans (le_max_left _ _)) (hb' t ht.le htT) v p
  refine ⟨exp (decay K C * T) * a.L₀,by positivity,beta a.L₀ C T,beta_pos hL hC hT,?_⟩
  intro t ht v
  apply (widening_bound_until h hK hL hC hb' hi.gaussian hc t ht.1 ht.2 v).trans
  rw [mul_assoc]
  have hβ : beta a.L₀ C T ≤ beta a.L₀ C t :=
    inv_anti₀ (add_pos_of_pos_of_nonneg hL (mul_nonneg (by positivity) ht.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (by unfold decay; positivity))) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg _))) hL.le

theorem IsClassicalLandauSolution.local_upper_of_local_norms
    (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hb : LocallyBoundedLandau f) : LocalGaussianUpper f :=
  IsClassicalLandauSolution.local_upper_of_control h hi.control hb


theorem locallyBoundedLandau_of_decay
    (h : IsClassicalLandauSolution f σ)
    (hd : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ t, 0 < t → t ≤ T →
      ∀ v, f t v * bracket v ^ 4 ≤ M) : LocallyBoundedLandau f := by
  intro T hT
  obtain ⟨M,hm⟩ := hd T hT
  let B := fun v : Velocity => M * (bracket v ^ 4)⁻¹
  have hi : Integrable B := integrable_bracket_inv_four.const_mul M
  refine ⟨max M (∫ v, B v),?_⟩
  intro t ht htT
  have hb (v : Velocity) : f t v ≤ B v := by
    rw [show B v = M / bracket v ^ 4 from (div_eq_mul_inv _ _).symm]
    exact (le_div_iff₀ (pow_pos (bracket_pos v) 4)).mpr (hm t ht htT v)
  have hf : Integrable (f t) := hi.mono' (h.space t ht).continuous.aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (h.nonneg t ht.le v)]; exact hb v)
  refine ⟨hf,(integral_mono hf hi hb).trans (le_max_right _ _),fun v => ?_⟩
  exact ((le_mul_of_one_le_right (h.nonneg t ht.le v) (one_le_pow₀ (bracket_ge_one v))).trans
    (hm t ht htT v)).trans (le_max_left _ _)

end FengWangKac
