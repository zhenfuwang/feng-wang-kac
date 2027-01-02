import FengWangKac.BoltzmannTransversePeakWindow

/-! # Summing the resolved return on a grid of disjoint balls -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

theorem packing (hf : PositiveDensity f) (hc : Continuous f)
    (hr : 0 < r) (he : 2*r ≤ π/2) (hθ : ∀ i, θ i ∈ slot r i)
    (hM : 1 ≤ M) (hX : 1 ≤ X) (hd : |ξ₀'.1| ≤ M*X) (h : 1/M ≤ |ξ₀'.1|)
    (hw : Resolves f x (region M X r) (mesh M r n)) :
    (∑ p : Fin n × Fin n, unitVol * (mesh M r n)^3 *
      (f (x+center (θ p.1) p.2 ξ₀')-f x/8)) ≤
      sectionValue f x (region M X r) (mesh M r n) (partner x ξ₀') := by
  let R := region M X r
  let a := mesh M r n
  let S := discs θ M r ξ₀'
  have hi := (window_expected hf hc x R).integrable
  have hs (p : Fin n × Fin n) : S p ⊆ strip (incoming (x,partner x ξ₀'):Velocity) R a :=
    disks hr he (hθ _) hM hX hd _ _
  have hj := setIntegral_mono_set hi.integrableOn
    (ae_of_all _ (fun z => local_nonneg hf x R (x+z))) (Eventually.of_forall (iUnion_subset hs))
  have hm (p : Fin n × Fin n) : MeasurableSet (S p) := measurableSet_closedBall
  erw [integral_iUnion_fintype hm (disjoint hr he hθ hM h) (fun _ => hi.integrableOn)] at hj
  refine le_trans (Finset.sum_le_sum ?_) hj
  intro p _
  let y := center (θ p.1) p.2 ξ₀'
  have hn := count p.1
  have ha : 0 < a := by unfold a mesh; positivity
  have h₀ : y ∈ S p := mem_closedBall_self (half_pos ha).le
  have hb := setIntegral_mono_on
    (integrableOn_const (show volume (closedBall y (a/2)) ≠ ⊤ from measure_closedBall_lt_top.ne))
    hi.integrableOn (hm p) (fun z hz => hw y (hs p h₀).1 z hz (hs p hz).1)
  erw [setIntegral_const,smul_eq_mul,volume_half ha] at hb
  exact hb

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
