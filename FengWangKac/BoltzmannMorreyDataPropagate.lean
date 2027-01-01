import FengWangKac.BoltzmannMorreyDataPreserve

/-! # Propagation of initial Morrey bounds without a waiting time -/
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

theorem propagate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Charges b ν₀ G) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hj : κ < j) (hF : ∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀)
    (hc : 0 < c) (hC : 0 < C) (hfr : Frozen.Portion.Estimate b ν₀ c₀ 128 c C)
    (ha : a ∈ Ioc (0:ℝ) 1) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hw : ∀ z ∈ Icc (0:ℝ) T, Control (u z) κ a P ε n)
    (hstart : ∀ ρ ∈ Ioc (0:ℝ) 1, Scale (u 0) a κ j ρ)
    (hr : r₀ ∈ Ioc (0:ℝ) 1) (hε : ε ≤ r₀^j)
    (hr' : ∀ ρ ∈ Ioc (0:ℝ) r₀,
      Ready π₁ (nearCost γ G) C P c δ ρ ∧ 2*ρ ≤ ρ^π₁.q) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ ρ ∈ Ioc (0:ℝ) 1, Scale (u t) a κ j ρ := by
  have hj' := hκ.trans hj
  have hε' := hε.trans (Real.rpow_le_one hr.1.le hr.2 hj'.le)

  let E := fun ρ => ∀ t ∈ Icc (0:ℝ) T, Scale (u t) a κ j ρ
  have h : ∀ ρ ∈ Ioc (0:ℝ) 1, E ρ := by
    refine all_radii (q := π₁.q) (fun ρ hρ => (hr' ρ hρ).2) ?_ ?_
    · intro ρ hρ t ht
      have hp : ρ ∈ Ioc (0:ℝ) 1 := ⟨hr.1.trans_le hρ.1,hρ.2⟩
      exact (hw t ht).base (hl.density _ ht.1) ha.1 hp
        (hε.trans (Real.rpow_le_rpow hr.1.le hρ.1 hj'.le))
    intro ρ hρ ih t ht
    refine preserve hl hb hG hν he hκ hj hF hc hC hfr ha hε' hn hn' hw
      (hr' _ hρ).1 ht (hstart _ ⟨hρ.1,hρ.2.trans hr.2⟩) ?_
    intro z hz R hR
    exact ih R hR z ⟨hz.1,hz.2.trans ht.2⟩
  exact fun t ht ρ hρ => h ρ hρ t ht

theorem prepare (hg : Growth f 0 K j) (ha : a ∈ Ioc (0:ℝ) 1)
    (hk : K*a^(j-κ) ≤ 1) : ∀ ρ ∈ Ioc (0:ℝ) 1, Scale f a κ j ρ := by
  intro ρ hρ
  have hh := hg (a*ρ) (mul_pos ha.1 hρ.1) (mul_pos ha.1 hρ.1).le
    (mul_le_one₀ ha.2 hρ.1.le hρ.2)
  rw [Real.mul_rpow ha.1.le hρ.1.le,← mul_assoc] at hh
  rw [Real.rpow_sub ha.1,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos ha.1 _),one_mul] at hk
  exact hh.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hρ.1.le _))

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
