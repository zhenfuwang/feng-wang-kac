import FengWangKac.BoltzmannCapMassIteration

/-! # Subcritical growth on a full terminal interval -/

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

theorem complete_interval (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Charges b ν₀ G) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hj : κ < j) (hF : ∀ t ≥ 0, LowerBall (u t) c₀)
    (hc : 0 < c) (hC : 0 < C) (hfr : Frozen.Estimate b ν₀ c₀ 128 c C)
    (ha : a ∈ Ioc (0:ℝ) 1) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hδ : 0 < δ) (hT : 0 ≤ T-δ*a^ν₀) (hw : Window u T κ ν₀ a P δ ε n)
    (hr : r₀ ∈ Ioc (0:ℝ) 1) (hε : ε ≤ r₀^j)
    (hr' : ∀ ρ ∈ Ioc (0:ℝ) r₀,
      Ready π₁ (nearCost γ G) C P c δ ρ ∧ 2*ρ ≤ ρ^π₁.q) :
    ∀ t ∈ Icc (T-δ*a^ν₀/2) T, ∀ ρ ∈ Ioc (0:ℝ) 1, Scale (u t) a κ j ρ := by
  have hj' := hκ.trans hj
  have hε' := hε.trans (Real.rpow_le_one hr.1.le hr.2 hj'.le)

  let E := fun ρ => ∀ t ∈ Icc (start T δ a ν₀ ρ) T, Scale (u t) a κ j ρ
  have h : ∀ ρ ∈ Ioc (0:ℝ) 1, E ρ := by
    refine all_radii (q := π₁.q) (fun ρ hρ => (hr' ρ hρ).2) ?_ ?_
    · intro ρ hρ t ht
      have hp : ρ ∈ Ioc (0:ℝ) 1 := ⟨hr.1.trans_le hρ.1,hρ.2⟩
      have hs := (start_bounds hδ ha.1 hb.exponent.1 T hp).1.trans ht.1
      exact (hw t ⟨hs,ht.2⟩).base (hl.density _ (hT.trans hs)) ha.1 hp
        (hε.trans (Real.rpow_le_rpow hr.1.le hρ.1 hj'.le))
    intro ρ hρ ih t ht
    refine stage hl hb hG hν he hκ hj hF hc hC hfr ha hε' hn hn' hδ hT hw
      (hr' _ hρ).1 ht ?_
    intro z hz R hR
    refine ih R hR z ⟨?_,hz.2.trans ht.2⟩
    exact (earlier ha.1 hδ hb.exponent.1 (Real.rpow_pos_of_pos hρ.1 _) hR.1 T).trans hz.1
  intro t ht ρ hρ
  exact h ρ hρ t ⟨(start_bounds hδ ha.1 hb.exponent.1 T hρ).2.trans ht.1,ht.2⟩

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
