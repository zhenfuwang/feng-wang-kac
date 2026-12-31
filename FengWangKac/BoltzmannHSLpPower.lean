import FengWangKac.BoltzmannHSLpHighTimes

/-! # Time integrability of the scaled essential maximum rules out blowup -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



/-- An integrable upper envelope for the power of the essential maximum.
The exponent is allowed to be strictly less than one. -/
def PowerBudget (u : ℝ → Velocity → ℝ) (α T : ℝ) : Prop :=
  ∃ H : ℝ → ℝ, IntervalIntegrable H volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ v ∂volume, (u t v)^α ≤ H t

theorem window_cost (hM : 0 < M) (α P : ℝ) :
    window α P M * M^α = 1 / (2*(α*(P+1/2))) := by
  rw [window,div_mul_eq_mul_div,← Real.rpow_add hM,neg_add_cancel,Real.rpow_zero]

theorem PowerBudget.small_intervals (h : PowerBudget u α T) (hT : 0 ≤ T)
    (hα : 0 < α) (hP : 0 < P) :
    ∀ᶠ M in atTop, ∀ τ ∈ Ioc (window α P M) T,
      ¬ Icc (τ-window α P M) τ ⊆ highTimes u T M := by
  obtain ⟨H,hi,hh⟩ := h
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc)
    (1/(2*(α*(P+1/2)))) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (window_limit hα P).eventually (gt_mem_nhds hδ)] with M hM hl
  intro τ hτ hu
  have hw := window_pos hα hP hM
  have hτ' : τ ∈ Icc 0 T := ⟨(hw.trans hτ.1).le,hτ.2⟩
  have hs : τ - window α P M ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hτ.1.le,(sub_le_self _ hw.le).trans hτ.2⟩
  have hst := sub_le_self τ hw.le
  have ht := hd τ hτ' _ hs (by rw [Real.dist_eq,sub_sub_cancel,abs_of_pos hw];exact hl)
  have hj (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable H volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT];exact Icc_subset_Icc_right ht.2)
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left (hj _ hτ') (hj _ hs),
    ← window_cost hM] at ht
  have hb : (fun _ => M^α) ≤ᵐ[volume.restrict (Icc (τ-window α P M) τ)] H := by
    have he := ae_mono (Measure.restrict_mono (Icc_subset_Icc hs.1 hτ.2) le_rfl) hh
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht ht'
    by_contra! hc'
    apply (hu ht').2
    filter_upwards [ht] with v hv
    by_contra! ha
    exact hc'.not_ge ((Real.rpow_le_rpow hM.le ha.le hα.le).trans hv)
  have ha := intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const
    ((hj _ hs).symm.trans (hj _ hτ')) hb
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at ha
  exact ht.not_ge (ha.trans (le_abs_self _))

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem power_iff_ceiling (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hα : 0 < α) (he : γ+α = -2) (hT : 0 < T) :
    PowerBudget u α T ↔ ∃ M, Ceiling u T M := by
  constructor
  · intro hu
    by_contra hh
    obtain ⟨P,hP,hp⟩ := h.high_interval hf hb hg hd hα he
    obtain ⟨M,hM,hl⟩ := ((eventually_ge_atTop C).and
      (hu.small_intervals hT.le hα hP)).exists
    obtain ⟨τ,hτ,ht⟩ := hp T hT hh M hM
    exact hl τ hτ ht
  rintro ⟨M,hu⟩
  refine ⟨fun _ => M^α,intervalIntegrable_const,?_⟩
  filter_upwards [hu,ae_restrict_mem measurableSet_Icc] with t ht ht'
  filter_upwards [ht] with v hv
  exact Real.rpow_le_rpow ((h.density t ht'.1).nonneg _) hv hα.le

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
