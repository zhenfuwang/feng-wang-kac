import FengWangKac.BoltzmannAppendixRatio

/-! # Logarithmic derivatives with the quadratic Gaussian part separated -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem RelativeCap.log (h : RelativeCap f M) (hf : ContDiff ℝ 2 f)
    (hp : ∀ v, 0 < f v) :
    (∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ M) ∧
    ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ M + M^2 := by
  have hd := hf.differentiable (by norm_num)
  have he : fderiv ℝ (logDensity f) = fun v => (f v)⁻¹ • fderiv ℝ f v :=
    funext fun v => ((hd v).hasFDerivAt.log (hp v).ne').fderiv
  rw [he]
  constructor
  · intro v
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp v)).le,inv_mul_eq_div,
      div_le_iff₀ (hp v)]
    exact h.1 v
  intro v
  have hv := hp v
  have hi : HasFDerivAt (fun x => (f x)⁻¹)
      (-(f v ^ 2)⁻¹ • fderiv ℝ f v) v := by
    convert (hasDerivAt_inv hv.ne').comp_hasFDerivAt v (hd v).hasFDerivAt using 1
  have hdd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  refine (Packets.derivative_smul hi.differentiableAt (hdd v)).trans ?_
  rw [hi.fderiv,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0 < (f v ^ 2)⁻¹),
    abs_of_pos (inv_pos.mpr hv),mul_assoc,← sq]
  apply add_le_add
  · rw [inv_mul_eq_div,div_le_iff₀ hv]
    exact h.2 v
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < f v^2),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.1 v) _

theorem profile_inverse (s : ℝ) (f : Velocity → ℝ) :
    profile (-s) (profile s f) = f := funext (profile_equation s f)

theorem score_split (hc : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v) (s : ℝ) :
    fderiv ℝ (logDensity f) = fun v =>
      -(2*s) • innerSL ℝ v + fderiv ℝ (logDensity (profile s f)) v := by
  have h₀ (v) : 0 < profile s f v := mul_pos (exp_pos _) (hp v)
  have hd : ContDiff ℝ 2 (logDensity (profile s f)) :=
    (profile_smooth hc s).log fun v => (h₀ v).ne'
  have he := profile_log h₀ (-s)
  rw [profile_inverse] at he
  rw [he]
  funext v
  refine (((Packets.norm_squared_deriv v).const_mul (-s)).add
    (hd.differentiable (by norm_num) v).hasFDerivAt).fderiv.trans ?_
  ext z
  simp
  ring

theorem physical_log_bounds (hc : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (hs : 0 < s) (hh : RelativeCap (profile s f) M) :
    (∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ 2*s*‖v‖ + M) ∧
    ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ 2*s + (M+M^2) := by
  have h₀ (v) : 0 < profile s f v := mul_pos (exp_pos _) (hp v)
  have h₁ := profile_smooth hc s
  have hd : ContDiff ℝ 2 (logDensity (profile s f)) := h₁.log fun v => (h₀ v).ne'
  obtain ⟨ha,hb⟩ := hh.log h₁ h₀
  rw [score_split hc hp s]
  constructor
  · intro v
    refine (norm_add_le _ _).trans (add_le_add ?_ (ha v))
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),innerSL_apply_norm]
  intro v
  have hdd := (hd.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v
  let P := -(2*s) • (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ)
  change ‖fderiv ℝ (⇑P + fderiv ℝ (logDensity (profile s f))) v‖ ≤ _
  rw [(P.hasFDerivAt.add hdd.hasFDerivAt).fderiv]
  refine (norm_add_le P (fderiv ℝ (fderiv ℝ (logDensity (profile s f))) v)).trans
    (add_le_add ?_ (hb v))
  refine P.opNorm_le_bound (by positivity) fun z => ?_
  rw [show P z = -(2*s) • innerSL ℝ z from rfl,norm_smul,norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),innerSL_apply_norm]

end Regularized
end Appendix

end FengWangKac.Boltzmann
