import FengWangKac.BoltzmannDampingCollision
import FengWangKac.BoltzmannDampingLoss
import FengWangKac.BoltzmannHSLkUniform
import FengWangKac.BoltzmannContinuationTime

/-! # First contact with a constant ceiling from an arbitrary stopped time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


private theorem left_derivative (hs : 0 ≤ s) (ht : t ∈ Ioc s τ)
    {g : ℝ → ℝ} (hd : HasDerivWithinAt g d (Icc 0 τ) t)
    (hm : ∀ r ∈ Ico s t, g r < g t) : 0 ≤ d := by
  have hst : Ico s t ⊆ Icc 0 τ := fun _ h => ⟨hs.trans h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico s t by simp)).mp (hd.mono hst)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  apply ge_of_tendsto hh
  filter_upwards [Ico_mem_nhdsLT ht.1] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r hr).le) (sub_nonpos.mpr hr.2.le)

private theorem first_contact (hu : LogSolution b γ u τ c C a A L)
    (hs : s ∈ Icc 0 τ) (hM : 0 < M) (hi : ∀ v, u s v < M)
    (ht : t ∈ Icc s τ) (hv : M ≤ u t v) :
    ∃ r ∈ Ioc s τ, ∃ w, u r w = M ∧ (∀ y, u r y ≤ M) ∧
      (∀ t ∈ Ico s r, ∀ y, u t y < M) := by
  obtain ⟨R,hR⟩ := Decay.gaussian_far C hu.initial.bounds.decay (half_pos hM)
  let Z := Icc s τ ×ˢ Metric.closedBall (0 : Velocity) R
  let S := Z ∩ (Function.uncurry u) ⁻¹' Ici M
  have hk : IsCompact Z := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hz : ContinuousOn (Function.uncurry u) Z := (joint hu).mono
    (fun _ hz => ⟨⟨hs.1.trans hz.1.1,hz.1.2⟩,mem_univ _⟩)
  have hc : IsCompact S :=
    hk.of_isClosed_subset (hz.preimage_isClosed_of_isClosed hk.isClosed isClosed_Ici)
      inter_subset_left
  have hmem (r : ℝ) (hr : r ∈ Icc s τ) (y : Velocity) (hy : M ≤ u r y) : (r,y) ∈ S := by
    have hr' : r ∈ Icc 0 τ := ⟨hs.1.trans hr.1,hr.2⟩
    refine ⟨⟨hr,?_⟩,hy⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hfar
    have hu' := hy.trans (((hu.slice r hr').bounds.upper y).trans (hR y hfar.le))
    linarith only [hM,hu']
  obtain ⟨⟨r,w⟩,hr,hmin⟩ := hc.exists_isMinOn ⟨(t,v), hmem t ht v hv⟩
    continuous_fst.continuousOn
  have hr' : r ∈ Icc s τ := hr.1.1
  have hw : M ≤ u r w := hr.2
  have hsr : s < r := lt_of_le_of_ne hr'.1 (fun he => (hi w).not_ge (he.symm ▸ hw))
  have he (z : ℝ) (hz : z ∈ Ico s r) (y : Velocity) : u z y < M := by
    by_contra! hge
    exact hz.2.not_ge (@hmin (z,y) (hmem z ⟨hz.1,hz.2.le.trans hr'.2⟩ y hge))
  have hm (y : Velocity) : u r y ≤ M := by
    by_contra! hgt
    obtain ⟨z,hz,hze⟩ := intermediate_value_Icc hsr.le
      ((hu.continuous_time y).mono (Icc_subset_Icc hs.1 hr'.2))
      (show M ∈ Icc (u s y) (u r y) from ⟨(hi y).le,hgt.le⟩)
    have hzr : z < r := lt_of_le_of_ne hz.2 (by
      intro h
      subst z
      exact hgt.ne hze.symm)
    exact (he z ⟨hz.1,hzr⟩ y).ne hze
  exact ⟨r,⟨hsr,hr'.2⟩,w,le_antisymm (hm w) hw,hm,he⟩

theorem below (hu : LogSolution b γ u τ c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : s ∈ Icc 0 τ) (hM : 0 < M) (hi : ∀ v, u s v < M)
    (hc : ∀ r ∈ Ioc s τ, ∀ v, u r v = M → (∀ y, u r y ≤ M) → softQ b γ (u r) v < 0) :
    ∀ t ∈ Icc s τ, ∀ v, u t v < M := by
  intro t ht v
  by_contra! hge
  obtain ⟨r,hr,w,hw,hm,he⟩ := first_contact hu hs hM hi ht hge
  have hr' : r ∈ Icc 0 τ := ⟨hs.1.trans hr.1.le,hr.2⟩
  have hh := left_derivative hs.1 hr (time_within hu hb hγ hr' w)
    (fun z hz => (he z hz w).trans_eq hw.symm)
  exact (hc r hr w hw hm).not_ge hh

end Continuation.Damping
end FengWangKac.Boltzmann
