import FengWangKac.BoltzmannHSUfBase

/-! # Fréchet jet estimates from scalar directional control -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : Velocity → U} {S : Set (U →L[ℝ] ℝ)}

def Tests (S : Set (U →L[ℝ] ℝ)) : Prop :=
  ∀ ⦃X : U⦄ ⦃r : ℝ⦄, 0 ≤ r → (∀ φ ∈ S, |φ X| ≤ r) → ‖X‖ ≤ r

def up (S : Set (U →L[ℝ] ℝ)) : Set ((Velocity →L[ℝ] U) →L[ℝ] ℝ) :=
  {ψ | ∃ φ ∈ S, ∃ ξ : Velocity, ‖ξ‖ ≤ 1 ∧ ψ = φ.comp (ContinuousLinearMap.apply ℝ U ξ)}

theorem Tests.up (hs : Tests S) : Tests (HigherOrder.up S) := by
  intro X r hr h
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hr fun ξ hξ => hs hr fun φ hφ => ?_
  exact h _ ⟨φ,hφ,ξ,hξ.le,rfl⟩

theorem Tests.jet (hs : Tests S) (hM : 0 ≤ M)
    (hc : ContDiff ℝ (d : WithTop ℕ∞) F)
    (hh : ∀ φ ∈ S, Holder k α M d (φ ∘ F)) : Jet k d F M := by
  have hv (v : Velocity) : ‖F v‖ ≤ M*tail k v :=
    hs (mul_nonneg hM (tail_pos _ _).le) (fun φ hφ => (hh φ hφ).size v)
  induction d generalizing U with
  | zero => exact ⟨hc.continuous,hv⟩
  | succ d ih =>
    rw [Nat.cast_succ] at hc
    obtain ⟨hd,_,hc'⟩ := contDiff_succ_iff_fderiv.mp hc
    have hi (ψ) (hψ : ψ ∈ HigherOrder.up S) :
        Holder k α M d (ψ ∘ fderiv ℝ F) := by
      obtain ⟨φ,hφ,ξ,hξ,rfl⟩ := hψ
      have he : (φ.comp (ContinuousLinearMap.apply ℝ U ξ)) ∘ fderiv ℝ F =
          along ξ (φ ∘ F) := by
        funext v
        rw [along,fderiv_comp v (φ.differentiable _) (hd v),φ.fderiv]
        rfl
      rw [he]
      exact (hh φ hφ).next hξ
    exact ⟨hd,hv,ih hs.up hc' hi fun v => hs.up (mul_nonneg hM (tail_pos _ _).le)
      (fun ψ hψ => (hi ψ hψ).size v)⟩

theorem Holder.jet (hf : Holder k α M d f) : Jet k d f M := by
  have hs : Tests ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) := by
    intro X r hr h
    rw [Real.norm_eq_abs]
    exact h _ (mem_singleton _)
  refine hs.jet hf.nonneg hf.smooth (α := α) ?_
  intro φ hφ
  obtain rfl := mem_singleton_iff.mp hφ
  exact hf

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
