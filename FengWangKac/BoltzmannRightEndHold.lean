import FengWangKac.BoltzmannRightEndDrift

/-! # A definite time of persistence from a common pressure bound -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

theorem persistence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ)
    (hG : Charges b ν₀ G) (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : 0 < r) (hu : r ≤ 1) (hK : 0 ≤ K)
    (ht : 2*cost γ ν₀ G*K*(t-s) ≤ r^ν₀)
    (hp : ∀ z ∈ Icc s t, Kato.Budget (u z) r κ K) :
    CapMass.peak (u s) r ≤ 2*CapMass.peak (u t) r := by
  have h₁ := path_lip hl hr hu
  obtain ⟨τ,hτ,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    (h₁.continuousOn.mono (show Icc s t ⊆ Ici 0 from fun _ hv => hs.trans hv.1))
  have hτ' := hs.trans hτ.1
  have h₂ : Icc τ t ⊆ Ici 0 := fun _ hy => hτ'.trans hy.1
  have h₃ : Ioc τ t ⊆ Ioi 0 := fun _ hy => hτ'.trans_lt hy.1
  let M := CapMass.path u r τ
  have hM : 0 ≤ M := by
    obtain ⟨x,hx⟩ := exists_peak hl hτ' hr hu
    exact (CapMass.cap_nonneg (hl.density _ hτ') r x).trans_eq hx.eq.symm
  have hc := cost_nn (ν₀ := ν₀) S.soft (zero_le_one.trans hG.size)
  have hpow : 0 < r^ν₀ := by positivity
  have hh : M ≤ CapMass.path u r t + cost γ ν₀ G*K*M/r^ν₀*(t-τ) := by
    refine backward_step hτ.2 (h₁.mono h₂) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono h₃ le_rfl) (path_ae hl hb hν hr hu)] with y hy ha
    have hy' : y ∈ Icc s t := ⟨hτ.1.trans hy.1.le,hy.2⟩
    obtain ⟨x,hx,hd⟩ := ha
    rw [hd,le_div_iff₀' hpow]
    exact (motion hl hb hν he hk hG (hs.trans hy'.1) hr (hp _ hy') hx).trans
      (mul_le_mul_of_nonneg_left (hm hy') (mul_nonneg hc hK))
  have hw : cost γ ν₀ G*K*M/r^ν₀*(t-τ) ≤ M/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hpow]
    have ht' := (mul_le_mul_of_nonneg_left (sub_le_sub_left hτ.1 t)
      (by positivity : 0 ≤ 2*cost γ ν₀ G*K)).trans ht
    linarith only [mul_le_mul_of_nonneg_left ht' hM]
  exact (hm (left_mem_Icc.mpr hst)).trans
    (show M ≤ 2*CapMass.path u r t by linarith only [hh,hw])

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
