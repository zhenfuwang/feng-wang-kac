import FengWangKac.BoltzmannBackwardRadial

/-! # Integrable fractional deflections weighted by a local velocity probe -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

def loss (f : Velocity → ℝ) (ξ : Velocity) (r δ : ℝ) (x : Event) :=
  (r⁻¹)^δ * deflection x^δ * probe ξ r x.1.1 * product f f x.1

theorem loss_nn (hf : PositiveDensity f) (hr : 0 < r) (ξ : Velocity) (δ : ℝ) (x : Event) :
    0 ≤ loss f ξ r δ x :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (rpow_nonneg (deflection_nonneg x) _)) (probe_pos _ _ _).le) (product_pos hf _).le

theorem loss_meas (hf : Measurable f) (ξ : Velocity) (r δ : ℝ) :
    Measurable (loss f ξ r δ) := by
  have hp : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  exact ((measurable_const.mul (deflection_measurable.pow_const _)).mul
    ((probe_meas ξ r).comp measurable_fst.fst)).mul (hp.comp measurable_fst)

theorem loss_le (hf : PositiveDensity f) (hr : 0 < r)
    (b : Angular) (γ δ : ℝ) (ξ : Velocity) (p : Pair) (σ : Direction) :
    full b γ (p,σ) * loss f ξ r δ (p,σ) ≤
      ((r⁻¹)^δ * pairWeight γ δ f ξ r p) * powerWeight b δ (dot (incoming p) σ) := by
  by_cases hs : speed p = 0
  · have he : full b γ (p,σ) = 0 := by simp [full,isotropic,hs]
    rw [he,zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (pair_nn hf _ _ _ _ _))
      (powerWeight_nonneg _ _ _)
  have hp := (speed_nonneg p).lt_of_ne (Ne.symm hs)
  rw [full_eq hs,loss,deflection,pairWeight,powerWeight,Real.mul_rpow hp.le
    (arccos_nonneg _),rpow_add hp,cosine,dot]
  exact le_of_eq (by ring)

theorem loss_bound (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hB : Expected volume (fun v => f v^3) B) (ξ : Velocity) (hr : 0 < r) :
    Expected (full b γ).law (loss f ξ r δ)
      ((r⁻¹)^δ * angleMoment b δ * cost γ δ B * average f ξ r) := by
  have hp := pair_estimate hγ hd hu hf hm hB ξ hr
  have hc : 0 ≤ (r⁻¹)^δ := by positivity
  let a := angleMoment b δ
  have he : Expected events (fun x => full b γ x * loss f ξ r δ x)
      (a * ((r⁻¹)^δ * (cost γ δ B * average f ξ r))) := by
    refine Fisher.Temporal.joint ((full b γ).measurable.mul (loss_meas hm ξ r δ))
      (fun x => mul_nonneg ((full b γ).nonneg _) (loss_nn hf hr _ _ _))
      ((hp.scale hc).scale (angleMoment_nonneg b δ)) (ae_of_all _ fun p => ?_)
    have hq : Expected surface (fun σ => powerWeight b δ (dot (incoming p) σ)) a :=
      ⟨hb.power_integrable ha _,(angleMoment_eq b δ _).le⟩
    rw [mul_comm (angleMoment b δ)]
    refine (hq.scale (mul_nonneg hc (pair_nn hf γ δ ξ r p))).mono
      ((((full b γ).measurable.mul (loss_meas hm ξ r δ)).comp measurable_prodMk_left))
      (fun σ => mul_nonneg ((full b γ).nonneg _) (loss_nn hf hr _ _ _))
      (loss_le hf hr b γ δ ξ p)
  change Expected (full b γ).pair.law _ _
  refine ⟨(full b γ).pair.law_integrable.mpr he.integrable,?_⟩
  rw [Jump.law_integral]
  exact he.le.trans_eq (by unfold a; ring)

end Continuation.Backward
end FengWangKac.Boltzmann
