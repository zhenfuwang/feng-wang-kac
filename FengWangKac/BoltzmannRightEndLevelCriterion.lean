import FengWangKac.BoltzmannRightEndTruncated

/-! # A right endpoint test in terms of truncated high level distributions -/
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

theorem Levels.of_bound (hb : ∀ᵐ v, f v ≤ Y) (hy : 0 < Y) (hr : r ∈ Ioc (0:ℝ) 1)
    (ha : α ≤ 3) (P : ℝ) : Levels f r α P Y := by
  intro x M hM
  have hz : volume (closedBall x r ∩ {v | M < f v}) = 0 := by
    apply measure_mono_null inter_subset_right
    simpa only [not_not] using ae_iff.mp (hb.mono fun _ hv => not_lt.mpr (hv.trans ((le_mul_of_one_le_right hy.le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (sub_nonpos.mpr ha))).trans hM)))
  rw [Measure.real,hz,ENNReal.toReal_zero,mul_zero]
  exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hr.1.le _)

theorem regular_truncated (h : LocallyBounded u s) (ha : κ+ν ≤ 3) (P : ℝ) :
    Truncated u s κ ν P := by
  obtain ⟨d,hd,M,hM,h⟩ := h
  have hd' := half_pos hd
  refine ⟨d/2,hd',fun c hc => ?_⟩
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Eventually.frequently
  filter_upwards [ht.eventually (eventually_ge_atTop ((d/2*M)/c))] with n hn
  refine ⟨fun _ => M,fun _ => hM,measurable_const,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    intro i _ _
    refine Levels.of_bound (h t ?_) hM ⟨radius_pos _,radius_one _⟩ ha P
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht'.1)]
    linarith [ht'.2]
  unfold truncate
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
    (le_add_of_nonneg_right hd'.le),add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hd'.le).trans ((div_le_iff₀' hc).mp hn)

theorem truncated_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) (hp : 1 < P) :
    Truncated u s κ ν₀ P ↔ LocallyBounded u s :=
  ⟨fun h => (h.small hl hs.le (by linarith [hb.exponent.1]) hp).regular hl hb he hk hs,
   fun h => regular_truncated h (by linarith [S.soft.1]) _⟩

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
