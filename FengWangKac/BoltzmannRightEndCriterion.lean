import FengWangKac.BoltzmannRightEndDivergence

/-! # Regularity is equivalent to a finite right integral on the angular cone -/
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

theorem ball_bound (hf : Density f) (h : ∀ᵐ v, f v ≤ M) (hr : 0 < r) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ (π*4/3*M)*r^3 := by
  refine (integral_mono_ae hf.integrable.integrableOn
    (integrableOn_const (isCompact_closedBall x r).measure_ne_top)
    (ae_restrict_of_ae h)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Measure.real,EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ π*4/3)]
  ring

theorem regular_finite (hl : S.Limit φ u) (he : κ = -(γ+ν₀)) (hs : 0 < s)
    (h : LocallyBounded u s) : Finite u s κ ν₀ := by
  obtain ⟨d,hd,M,hM,h⟩ := h
  refine ⟨d/2,half_pos hd,fun _ => π*4/3*M,fun _ => by positivity,
    integrableOn_const measure_Ioc_lt_top.ne,fun n => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro i _ _
  have ht' : t ∈ Metric.ball s d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have hf := hl.density _ (hs.trans ht.1).le
  have hr := radius_pos i
  refine peak_le fun x => (sample_ball hf hr x).trans ((ball_bound hf (h t ht') hr x).trans ?_)
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr (radius_one i)
      (by norm_num; linarith only [he,S.soft.1])) (by positivity)

theorem small_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) :
    Small u s κ ν₀ ↔ LocallyBounded u s :=
  ⟨fun h => h.regular hl hb he hk hs,fun h => (regular_finite hl he hs h).small⟩

theorem finite_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) :
    Finite u s κ ν₀ ↔ LocallyBounded u s :=
  ⟨fun h => h.small.regular hl hb he hk hs,regular_finite hl he hs⟩

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
