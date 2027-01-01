import FengWangKac.BoltzmannLogMorreyGlobal

/-! # A critical small-scale initial-data criterion for time-uniform chaos -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing

/-- The initial inverse moment can be arbitrarily large. The required
smallness of the weighted mass is independent of the initial radius, the
common velocity moment bound, and the individual regularity constants. -/
theorem _root_.FengWangKac.Boltzmann.ISV.near_critical_morrey
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hI : 1 ≤ I) (hτ : 0 < τ) (w : Velocity) :
    ∃ n k : ℕ, ∃ B : ℝ, ∃ ε > (0:ℝ), ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ η > (0:ℝ),
        ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L),
          ISV.Criterion (unfolded b) γ ν₀ Λ →
          (∀ x, (∫ v, f v * ‖v-x‖^(-κ)) ≤ I) →
          (∀ r ∈ Ioc (0:ℝ) R, ∀ x, (1+‖x‖)^n*(∫ v in closedBall x r, f v) ≤ ε*r^κ) →
          moment (2*(k+6)) f ≤ N → velocityEntropy f (thermal τ w) ≤ η →
          let Z := particles hf.slice hb.folded hγ
          ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
            UniformFloor q ∧ UniformChaos Z q ∧
            ∀ t ≥ 0, moment (2*(k+6)) (q t) ≤ M ∧
              ∀ x, (∫ v, q t v * ‖v-x‖^(-κ)) ≤ B := by
  obtain ⟨n,n₁,n₂,B,ε,ε₀,hε₀,h⟩ := setting hγ hb he hk hI hτ w
  refine ⟨n₁,n₂,B,ε₀,hε₀,fun N => ?_⟩
  obtain ⟨M,hM⟩ := h N
  refine ⟨M,?_⟩
  intro R hR
  obtain ⟨a₁,δ,hδ,hs⟩ := hM hR
  refine ⟨δ^2/2,by positivity,?_⟩
  intro Λ C a L f hf hg hP hi hm hv Z
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg.gap hg.square (by linarith only [he,hk])
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have hd : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have hκ : κ ∈ Ioo (0:ℝ) 3 := ⟨by linarith,by linarith only [he,hγ.1,hb.exponent.1]⟩
  have h₁ : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁ := fun r hr x =>
    (mul_le_mul_of_nonneg_left (CapMass.sample_ball hd hr.1 x)
      (by positivity : 0 ≤ (1+‖x‖)^n₁)).trans (hi r hr x)
  obtain ⟨q,hq,hu,_,hz⟩ := hs.global hl hb hf hg.gap hg.square he hk
    (initial_cuts hf hd hκ hP) h₁ hm hv
  exact ⟨q,⟨hu.initial,hq,hu.unique,hu.estimates,hu.fisher,hu.short⟩,hu.entropy,hu.lower,
    hu.chaos,fun t ht => ⟨(hz t ht).1,fun x => ((hz t ht).2 x).le⟩⟩

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
