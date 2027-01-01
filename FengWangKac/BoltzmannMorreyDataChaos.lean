import FengWangKac.BoltzmannMorreyDataGlobal
import FengWangKac.BoltzmannThermalTailChaos

/-! # An initial Morrey criterion for global regularity and uniform entropic chaos -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}
open Partial Partial.Smoothing

/-- For any fixed exponent strictly above the kinetic threshold and below
three, the entropy tolerance uses only a ball mass constant, one even
moment bound, the reference Maxwellian and the equation parameters. -/
theorem _root_.FengWangKac.Boltzmann.ISV.near_morrey
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hj : j ∈ Ioo (-(γ+ν₀)) 3) :
    ∃ n : ℕ, ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ (w : Velocity) (W N₀ : ℝ),
      ∃ X > (0:ℝ), ∃ η > (0:ℝ), ∃ M : ℝ,
        ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L),
          ISV.Criterion (unfolded b) γ ν₀ Λ →
          (∀ r ∈ Ioc (0:ℝ) 1, ∀ x, (∫ v in closedBall x r, f v) ≤ W*r^j) →
          moment (2*(n+6)) f ≤ N₀ → velocityEntropy f (thermal τ w) ≤ η →
          let Z := particles hf.slice hb.folded hγ
          ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
            UniformFloor q ∧ UniformChaos Z q ∧
            ∀ t ≥ (0:ℝ), moment (2*(n+6)) (q t) ≤ M ∧
              ∀ r ∈ Ioc (0:ℝ) 1, ∀ x, (∫ v in closedBall x r, q t v) ≤ X*r^j := by
  have hκ : 2 ≤ -(γ+ν₀) := by linarith
  obtain ⟨n,hn⟩ := stability hγ hb rfl hκ hj
  refine ⟨n,?_⟩
  intro τ hτ w W N₀
  obtain ⟨X,hX,η,hη,M,hh⟩ := hn hτ w W N₀
  refine ⟨128*X,by positivity,η,hη,M,?_⟩
  intro Λ C a L f hf hg hw hm he Z
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg.gap hg.square hc
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have h₀ : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have hi : Growth f 0 W j := fun r hr _ hu => peak_le fun x =>
    (sample_ball h₀ hr x).trans (hw r ⟨hr,hu⟩ x)
  obtain ⟨q,hs,hu,hq,hz⟩ := hh.global hl hb hf hg.gap hg.square hκ hj.1 hi hm he
  refine ⟨q,⟨hu.initial,hs,hu.unique,hu.estimates,hu.fisher,hu.short⟩,
    hu.entropy,hu.lower,hu.chaos,fun t ht => ⟨(hz t ht).2,fun r hr x => ?_⟩⟩
  have hg' := growth_congr (hz t ht).1 (hq t ht).symm
  simpa only [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall] using
    hg'.transfer (hl.density _ ht) (hq t ht) x hr.1 hr.2

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
