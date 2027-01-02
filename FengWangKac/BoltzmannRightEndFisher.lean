import FengWangKac.BoltzmannRightEndEnergy

/-! # A critical right integral test for localized physical Fisher information -/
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
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

theorem regular_energy (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) (h : LocallyBounded u s) :
    Observed Energy u s κ ν₀ := by
  obtain ⟨τ,hτ,B,hB,hw⟩ := energy_window hl hb he hk hs h
  refine ⟨τ,hτ,fun c hc => ?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Eventually.frequently
  filter_upwards [ht.eventually (eventually_ge_atTop ((τ*B)/c))] with n hn
  refine ⟨fun _ => B,fun _ => hB,measurable_const,
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht i _ _ => hw t ht _ (radius_pos i)),?_⟩
  unfold truncate
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
    (le_add_of_nonneg_right hτ.le),add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hτ.le).trans ((div_le_iff₀' hc).mp hn)

theorem shifts_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) :
    Observed Shifts u s κ ν₀ ↔ LocallyBounded u s := by
  have hv := hb.exponent.1
  refine ⟨fun h => ?_,fun h => to_shifts (regular_energy hl hb he hk hs h) hl hs.le⟩
  exact (shifts_small h hl hs.le hv (by linarith) (by linarith [S.soft.1])).regular hl hb he hk hs

theorem energy_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) :
    Observed Energy u s κ ν₀ ↔ LocallyBounded u s :=
  ⟨fun h => (shifts_iff hl hb he hk hs).mp (to_shifts h hl hs.le),
    regular_energy hl hb he hk hs⟩

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
