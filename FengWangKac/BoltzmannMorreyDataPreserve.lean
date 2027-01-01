import FengWangKac.BoltzmannMorreyDataDissipation

/-! # Propagation of a mass bound at a single radius from the initial time -/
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

theorem preserve (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Charges b ν₀ G) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hj : κ < j) (hF : ∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀)
    (hc : 0 < c) (hC : 0 < C) (hfr : Frozen.Portion.Estimate b ν₀ c₀ 128 c C)
    (ha : a ∈ Ioc (0:ℝ) 1) (hε : ε ≤ 1) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hw : ∀ z ∈ Icc (0:ℝ) T, Control (u z) κ a P ε n)
    (hr : Ready π₁ (nearCost γ G) C P c δ ρ)
    (ht : t ∈ Icc (0:ℝ) T) (hstart : Scale (u 0) a κ j ρ)
    (hs : ∀ z ∈ Icc (0:ℝ) t, Scales (u z) a κ j (ρ^π₁.q)) :
    Scale (u t) a κ j ρ := by
  have hρ := hr.1.small
  have ha' := ha.1
  have hρ' := hρ.1
  have h₂ : Icc (0:ℝ) t ⊆ Ici 0 := fun z h => h.1
  have h₃ : Ioc (0:ℝ) t ⊆ Ioi 0 := fun z h => h.1
  have hp := mul_pos ha.1 hρ.1
  have hu := mul_le_one₀ ha.2 hρ.1.le hρ.2
  refine wait_bound (Y := path u (a*ρ)) (s := 0) (t := t) ht.1 ((path_lip hl hp hu).mono h₂)
    (fun z h => (abs_of_nonneg (path_nonneg hl hp hu (h₂ h))).trans_le (path_le hl hp hu (h₂ h)))
    (π₁.factor_pos ha.1 hc hρ.1).le (by positivity : 0 ≤ a^κ*ρ^j) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono h₃ le_rfl) (path_ae hl hb hν hp hu)] with z hz hg
    obtain ⟨x,hx,hx'⟩ := hg
    have hz' := hz.1.le
    rw [hx',path,hx.eq]
    exact fun hh => damped π₁ (test_int hl hb hν hz' hp x) (hl.density z hz') hG
      S.soft he hκ hj ha hr.1 (hs _ ⟨hz.1.le,hz.2⟩) hx (hF _ ⟨hz',hz.2.trans ht.2⟩) hc hC hfr
      (hw z ⟨hz.1.le,hz.2.trans ht.2⟩) hε hn hn' hh hr.2.1
  · exact (mul_le_of_le_one_left (path_nonneg hl hp hu (le_refl 0))
      (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (π₁.factor_pos ha.1 hc hρ.1).le (sub_nonneg.mpr ht.1))))).trans hstart

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
