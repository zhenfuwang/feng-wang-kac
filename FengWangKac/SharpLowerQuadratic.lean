import FengWangKac.SharpLowerSeparation

/-! # A non-isotropic quadratic form has a nonzero tangential gradient -/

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
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}
open InnerProductSpace

def Symmetric (A : Velocity →L[ℝ] Velocity) : Prop :=
  ∀ v w, ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ

def NonScalar (A : Velocity →L[ℝ] Velocity) : Prop :=
  ¬ ∃ c : ℝ, ∀ v, A v = c • v

theorem quad_smooth (A : Velocity →L[ℝ] Velocity) : ContDiff ℝ ∞ (quad A) :=
  A.contDiff.inner ℝ contDiff_id

theorem Symmetric.gradient_eq (h : Symmetric A) (v : Velocity) :
    gradient (quad A) v = (2:ℝ) • A v := by
  apply ext_inner_right ℝ
  intro w
  have hh := (A.hasFDerivAt (x := v)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v)
  change HasFDerivAt (quad A) _ v at hh
  rw [gradient,toDual_symm_apply,hh.fderiv,real_inner_smul_left]
  change ⟪A v,w⟫_ℝ + ⟪A w,v⟫_ℝ = 2 * ⟪A v,w⟫_ℝ
  rw [h w v,real_inner_comm w]
  ring

theorem Symmetric.admissible (h : Symmetric A) : Admissible (quad A) := by
  refine ⟨quad_smooth _,⟨2*‖A‖,by positivity,?_⟩,‖A‖,norm_nonneg _,fun v =>
    (quad_bound _ _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))⟩
  intro x y
  rw [h.gradient_eq,h.gradient_eq,← smul_sub,← map_sub,norm_smul,
    Real.norm_of_nonneg zero_le_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm _) zero_le_two

theorem Symmetric.scalar (h : Symmetric A) (hh : ∀ v, ∃ r : ℝ, A v = r • v) :
    ∃ c : ℝ, ∀ v, A v = c • v := by
  obtain ⟨e,he⟩ := exists_ne (0 : Velocity)
  obtain ⟨c,hc⟩ := hh e
  have hx (x : Velocity) (hxe : ⟪x,e⟫_ℝ ≠ 0) : A x = c • x := by
    obtain ⟨a,ha⟩ := hh x
    have hs := h x e
    rw [ha,hc,real_inner_smul_left,real_inner_smul_right] at hs
    rwa [← mul_right_cancel₀ hxe hs]
  refine ⟨c,fun x => ?_⟩
  by_cases he' : ⟪x,e⟫_ℝ = 0
  · have hp : ⟪x+e,e⟫_ℝ ≠ 0 := by
      rw [inner_add_left,he',zero_add,real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr he)
    have ht := hx (x+e) hp
    rw [map_add,hc,smul_add] at ht
    exact add_right_cancel ht
  exact hx x he'

theorem Symmetric.active (h : Symmetric A) (hn : NonScalar A) :
    ∃ v : Velocity, v ≠ 0 ∧ testFlux (quad A) v 0 ≠ 0 := by
  by_contra! he
  apply hn
  apply h.scalar
  intro v
  by_cases hv : v = 0
  · exact ⟨0,by simp [hv]⟩
  have ht := he v hv
  rw [testFlux,h.gradient_eq,h.gradient_eq,map_zero,smul_zero,sub_zero,sub_zero,coulomb] at ht
  have hx := (smul_eq_zero.mp ht).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv))
  have hy := congrArg ((2:ℝ)⁻¹ • ·) (sub_eq_zero.mp hx)
  dsimp only at hy
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),smul_smul] at hy
  exact ⟨_,hy⟩

end FengWangKac.Sharp.Lower
