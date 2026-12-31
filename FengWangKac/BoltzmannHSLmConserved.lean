import FengWangKac.BoltzmannHSLmMeasures

/-! # Quadratic tests, momentum and kinetic energy along the limiting curve -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme

variable {S : Scheme b γ f} (h : S.Limit φ u)

theorem quadratic_square (S : Scheme b γ f) (hp : QuadraticTest ψ K) :
    ∃ M : ℝ, ∀ n, ∀ t ≥ 0,
      Expected volume (fun v => ψ v ^ 2 * S.path n t v) M := by
  obtain ⟨M,_,hM⟩ := S.moments 4
  refine ⟨K^2 * M,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have hx : Expected volume (Relaxation.weight 4 (S.path n t)) M :=
    ⟨Relaxation.weight_int hs (by decide),hM n t ht⟩
  refine (hx.scale (sq_nonneg K)).mono
    ((hp.measurable.pow_const _).mul hs.continuous.measurable)
    (fun v => mul_nonneg (sq_nonneg _) (hs.density.pos v).le) (fun v => ?_)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hp.bound v) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hh
  rw [Relaxation.weight,← mul_assoc,show 4 = 2*2 by decide,pow_mul,bracket_sq]
  exact mul_le_mul_of_nonneg_right hh (hs.density.pos v).le

namespace Limit
include h

theorem quadratic (ht : 0 ≤ t) (hp : QuadraticTest ψ K) :
    Integrable (fun v => ψ v * u t v) ∧
    Tendsto (fun n => ∫ v, ψ v * S.path (φ n) t v) atTop (𝓝 (∫ v, ψ v * u t v)) := by
  obtain ⟨M,hM⟩ := S.quadratic_square hp
  exact test_limit (V := fun n => S.path (φ n) t) (H := fun _ => ψ) (K := M)
    (fun n => (S.densities (φ n) ht).integrable) (fun n => (S.densities (φ n) ht).nonneg)
    (fun n => (S.densities (φ n) ht).mass) (h.density t ht).integrable (h.density t ht).mass
    (h.pointwise t ht) (fun _ => hp.measurable) (ae_of_all _ fun _ => tendsto_const_nhds)
    (fun n => hM (φ n) t ht)

theorem law_limit (ht : 0 ≤ t) (hp : QuadraticTest ψ K) :
    Tendsto (fun n => ∫ v, ψ v ∂velocityLaw (S.path (φ n) t)) atTop
      (𝓝 (∫ v, ψ v ∂velocityLaw (u t))) := by
  simp_rw [fun n => (S.densities (φ n) ht).law,(h.density t ht).law]
  exact (h.quadratic ht hp).2

theorem conserved (ht : 0 ≤ t) : SameMoments (u t) f := by
  have hm := (S.conserved 0 ht).mass
  refine ⟨(h.density t ht).mass.trans ((S.densities _ ht).mass.symm.trans hm),?_,?_⟩
  · intro w
    refine tendsto_nhds_unique (h.quadratic ht (momentum_test w)).2
      (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => ?_)
    exact ((S.conserved (φ n) ht).momentum w).symm
  refine tendsto_nhds_unique (h.quadratic ht energy_test).2
    (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => ?_)
  exact (S.conserved (φ n) ht).energy.symm

end Limit
end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
