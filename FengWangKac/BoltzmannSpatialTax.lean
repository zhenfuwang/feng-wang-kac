import FengWangKac.BoltzmannSpatialShort

/-! # Integration of the two velocity errors on a single ball -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}

def tax (γ M δ q R r s : ℝ) (f : Velocity → ℝ) (x : Velocity) (z : Spin × Velocity) :=
  block r x z.2 * (short γ M δ q R r s z.1 + fee γ R r s f x z.2 z.1)

def rate (γ M δ q R r s : ℝ) :=
  (6*M*r^(δ-q)*(s*R)^q*R^γ) * (R^3 * Morrey.price γ) + 36*M*R^γ*s

theorem tax_nn (hM : 0 < M) (hr : 0 < r) (hs : FoldAngle s) (hR : 0 < R)
    (z : Spin × Velocity) : 0 ≤ tax γ M δ q R r s f x z :=
  mul_nonneg (block_nn _ _ _) (add_nonneg (short_nn hM hr hs hR) (fee_nn hr hR hs))

theorem tax_meas (hf : Measurable f) (γ M δ q R r s : ℝ) (x : Velocity) :
    Measurable (tax γ M δ q R r s f x) := by
  have hp : Continuous (fun z : Spin × Velocity => partner z.2 z.1) :=
    continuous_partner continuous_snd continuous_fst
  have hx : Continuous (fun z : Spin × Velocity => partner x z.1) :=
    continuous_partner continuous_const continuous_fst
  have hk : Continuous (fun z : Spin × Velocity => Boltzmann.kick s z.1) :=
    continuous_kick continuous_const continuous_fst
  exact ((block_meas x r).comp measurable_snd).mul
    (((short_meas γ M δ q R r s).comp measurable_fst).add (measurable_const.mul
      ((measurable_const.mul ((hf.comp hp.measurable).sub (hf.comp hx.measurable)).abs).add
        (measurable_const.mul (((hf.comp (hp.sub hk).measurable).sub
          (hf.comp hp.measurable)).abs.div (measurable_const.add measurable_fst.fst.abs))))))

theorem tax_cost (hf : Profile f M δ) (hr : 0 < r) (hs : FoldAngle s)
    (hγ : VerySoft γ) (hR : 0 < R) (x : Velocity) (q : ℝ) :
    Expected ((spinLaw 0).prod volume) (tax γ M δ q R r s f x) (rate γ M δ q R r s * size r) := by
  have hn : 0 ≤ rate γ M δ q R r s := by
    have hm := hf.pos
    have ht := hs.1
    have hi := Morrey.price_nonneg γ
    unfold rate
    positivity
  have hm := (tax_meas hf.measurable γ M δ q R r s x).comp measurable_swap
  refine Fisher.Temporal.reverse (Fisher.Temporal.joint hm
    (fun z => tax_nn hf.pos hr hs hR z.swap) ((block_cost hr x).scale hn) ?_)
  refine ae_of_all _ fun v => ?_
  dsimp only [Function.comp_apply,Prod.swap_prod_mk,tax]
  by_cases hv : ‖v-x‖ ≤ 2*r
  · simp only [block_one hv,one_mul,mul_one]
    exact (short_cost hγ hf.pos hr hs hR).add (fees hf hr hR hs hv γ)
  have hz : block r x v = 0 :=
    indicator_of_notMem (fun h => hv (by simpa [mem_closedBall,dist_eq_norm] using h)) _
  simp only [hz,zero_mul,mul_zero]
  exact ⟨integrable_zero _ _ _,by simp⟩

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
