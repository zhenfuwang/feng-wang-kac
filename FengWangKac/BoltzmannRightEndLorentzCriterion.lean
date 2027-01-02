import FengWangKac.BoltzmannRightEndLorentz

/-! # Regularity at the exact velocity endpoint with a right time integral -/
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

theorem High.of_bound (h : ∀ᵐ v, f v ≤ M) (hM : 0 < M) (P : ℝ) : High f P M := by
  intro V hV
  have hz : volume {v | V < f v} = 0 := by
    simpa only [not_not] using ae_iff.mp (h.mono fun _ hv => not_lt.mpr (hv.trans hV))
  rw [Measure.real,hz,ENNReal.toReal_zero,mul_zero]
  exact Real.rpow_nonneg hM.le _

theorem Lorentz.of_integrable (hτ : 0 < τ) (hy : ∀ t, 0 < Z₁ t) (hm : Measurable Z₁)
    (hw : ∀ᵐ t ∂volume.restrict (Ioc s (s+τ)), High (u t) (3/(3-α)) (Z₁ t))
    (hi : IntegrableOn Z₁ (Ioc s (s+τ))) :
    Lorentz u s α := by
  refine ⟨τ,hτ,Z₁,hy,hm,hw,fun c hc => ?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Eventually.frequently
  filter_upwards [ht.eventually (eventually_ge_atTop ((∫ t in Ioc s (s+τ), Z₁ t)/c))] with n hn
  exact (integral_mono (truncate_int n α (fun t => (hy t).le) hm s (s+τ)) hi
    (fun _ => min_le_left _ _)).trans ((div_le_iff₀' hc).mp hn)

theorem regular_lorentz (h : LocallyBounded u s) (α : ℝ) : Lorentz u s α := by
  obtain ⟨d,hd,M,hM,h⟩ := h
  refine Lorentz.of_integrable (half_pos hd) (fun _ => hM) measurable_const ?_
    (integrableOn_const measure_Ioc_lt_top.ne)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine High.of_bound (h t ?_) hM _
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
  linarith [ht.2]

theorem lorentz_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : γ+ν₀ ≤ -2) (hs : 0 < s) :
    Lorentz u s (-γ) ↔ LocallyBounded u s := by
  have hγ := S.soft.1
  have ha : -(γ+ν₀)+ν₀ < 3 := by linarith
  have hp : 1 < 3/(3-(-(γ+ν₀)+ν₀)) := by
    rw [one_lt_div (sub_pos.mpr ha)]
    linarith [hb.exponent.1]
  refine ⟨fun h => (truncated_iff hl hb rfl (by linarith) hs hp).mp ?_,fun h => regular_lorentz h _⟩
  refine Lorentz.truncated ?_ hl hs.le ha
  rwa [show -(γ+ν₀)+ν₀ = -γ by ring]

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
