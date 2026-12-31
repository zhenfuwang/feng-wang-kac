import FengWangKac.BoltzmannHSUsUniform

/-! # Velocity peak integrability on the global viscosity limit -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Peaks
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity
variable {Y₀ κ : ℝ}
open Smoothing

theorem at_regular (h : ClassicalOutside b γ u) (ht : t ∈ smoothTimes u) (v : Velocity) :
    u t v ≤ height (u t) := by
  obtain ⟨M,_,hm⟩ := h.decay {t} isCompact_singleton (singleton_subset_iff.mpr ht) 0 0
  refine le_ciSup ⟨M,?_⟩ v
  rintro _ ⟨w,rfl⟩
  exact (le_abs_self _).trans ((hm t (mem_singleton _)).size.bound w)

theorem approach (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (ht : t ∈ smoothTimes (version S φ)) :
    Tendsto (fun n => height (S.path (φ n) t)) atTop (𝓝 (height (version S φ t))) := by
  have hc := smooth_version H hb h
  have hs := (smooth_convergence H hb h isCompact_singleton (singleton_subset_iff.mpr ht)).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs 0 0 (ε/2) (half_pos hε)] with n hn
  have he (v : Velocity) : |S.path (φ n) t v - version S φ t v| ≤ ε/2 :=
    (hn t (mem_singleton t)).size.bound v
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) (show 0 < t from ht.1).le
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) (half_lt_self hε)
  · rw [neg_le_sub_iff_le_add]
    apply ciSup_le
    intro v
    linarith only [dominates hf v,(abs_le.mp (he v)).1]
  · apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro v
    linarith only [at_regular hc ht v,(abs_le.mp (he v)).2]

theorem ae_regular (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ smoothTimes u := by
  have hn : ∀ᵐ t ∂volume, t ∉ singular u := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using (singular_bounds H hb h).2.1
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hz] with t ht hs ht'
  exact ⟨lt_of_le_of_ne hs.1 ht'.symm,ht⟩

theorem integrable (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hT : 0 ≤ T) (hα : 0 < α)
    (ha : α < (ν₀-σ)/(1-σ)) :
    IntegrableOn (fun t => height (version S φ t)^α) (Icc 0 T) := by
  obtain ⟨R,_,hr⟩ := uniform_integral H hb S hT hα ha
  refine (expected_frequently
    (V := fun n t => height (S.path (φ n) t)^α) (fun n => (hr (φ n)).integrable) ?_ ?_
    (Frequently.of_forall fun n => (hr (φ n)).le)).integrable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht.1
    exact Real.rpow_nonneg (height_pos hf).le _
  filter_upwards [ae_regular H hb (version_limit h) T] with t ht
  exact (approach H hb h ht).rpow_const (Or.inr hα.le)

theorem budget (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hT : 0 ≤ T) (hα : 0 < α)
    (ha : α < (ν₀-σ)/(1-σ)) : PowerBudget u α T := by
  refine ⟨fun t => height (version S φ t)^α,?_,?_⟩
  · rw [intervalIntegrable_iff,uIoc_of_le hT]
    exact (integrable H hb h hT hα ha).mono_set Ioc_subset_Icc_self
  filter_upwards [ae_regular H hb (version_limit h) T] with t ht
  have ht' := (show 0 < t from ht.1).le
  filter_upwards [version_eq h ht'] with v hv
  exact Real.rpow_le_rpow ((h.density _ ht').nonneg v)
    (hv.symm.trans_le (at_regular (smooth_version H hb h) ht v)) hα.le

end FengWangKac.Boltzmann.Continuation.Partial.Peaks
