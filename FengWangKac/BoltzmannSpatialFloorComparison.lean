import FengWangKac.BoltzmannSpatialFloorGain

/-! # Comparison on a finite interval with an additive loss -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}

theorem late_minimum {P : ℝ → ℝ} (h₀ : 0 ≤ s) (ht : s < t) (hs : t ≤ T)
    (hd : HasDerivWithinAt P L (Icc 0 T) t)
    (hm : ∀ r ∈ Icc s T, P t ≤ P r) : L ≤ 0 := by
  have hr : Ico s t ⊆ Icc 0 T :=
    fun _ h => ⟨h₀.trans h.1,h.2.le.trans hs⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico s t by simp)).mp (hd.mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht] at hh
  apply le_of_tendsto hh
  filter_upwards [Ico_mem_nhdsLT ht] with r h
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm r ⟨h.1,(hr h).2⟩))
    (sub_nonpos.mpr h.2.le)

/-- A moving amplitude and a separate spatially constant loss. -/
theorem compare_cap {H : ℝ → ℝ} (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (ht : s ≤ T) (hR : 1 ≤ R) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hd' : ∀ t, HasDerivAt H r t) (hh : ∀ t ∈ Icc s T, 0 ≤ H t)
    (hi : ∀ v, H s * Spread.cap R v ≤ u s v + d*s)
    (hg : ∀ t ∈ Icc s T, ∀ v, ‖v‖ < R → Touch (u t) v (H t) →
      r < softQ b γ (u t) v + d) (v : Velocity) :
    H T * Spread.cap R v ≤ u T v + d*T := by
  by_contra! he
  have hR' : 0 < R := by linarith
  let P := fun p : ℝ × Velocity => u p.1 p.2 + d*p.1 - H p.1 * Spread.cap R p.2
  let S := Metric.closedBall (0:Velocity) R
  have hv : v ∈ S := by
    simp only [S,Metric.mem_closedBall,dist_zero_right]
    by_contra! hx
    rw [Spread.cap_zero hR' hx.le,mul_zero] at he
    exact he.not_ge (add_nonneg ((hu.slice T (right_mem_Icc.mpr hu.time)).density.pos v).le
      (mul_nonneg hd hu.time))
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun t => (hd' t).continuousAt
  have hp : ContinuousOn P (Icc s T ×ˢ S) :=
    (((Continuation.joint hu).mono (fun _ hz => ⟨⟨hs.trans hz.1.1,hz.1.2⟩,mem_univ _⟩)).add
      (continuous_const.mul continuous_fst).continuousOn).sub
      (((ch.comp continuous_fst).mul ((Spread.cap_continuous R).comp continuous_snd)).continuousOn)
  obtain ⟨⟨t,w⟩,⟨ht',hw⟩,hmin⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMinOn
    ⟨(T,v),right_mem_Icc.mpr ht,hv⟩ hp
  have hn : P (t,w) < 0 :=
    lt_of_le_of_lt (hmin (show (T,v) ∈ Icc s T ×ˢ S from ⟨right_mem_Icc.mpr ht,hv⟩))
      (sub_neg.mpr he)
  change t ∈ Icc s T at ht'
  have hst : s < t := ht'.1.lt_of_ne (by
    intro h
    subst t
    exact hn.not_ge (sub_nonneg.mpr (hi w)))
  have h₀ : t ∈ Icc (0:ℝ) T := ⟨hs.trans ht'.1,ht'.2⟩
  have hf := (hu.slice t h₀).density
  have hm (z : Velocity) : P (t,w) ≤ P (t,z) := by
    by_cases hz : z ∈ S
    · exact hmin (show (t,z) ∈ Icc s T ×ˢ S from ⟨ht',hz⟩)
    simp only [S,Metric.mem_closedBall,dist_zero_right,not_le] at hz
    apply hn.le.trans
    simp only [P,Spread.cap_zero hR' hz.le,mul_zero,sub_zero]
    exact add_nonneg (hf.pos z).le (mul_nonneg hd h₀.1)
  have hn' : u t w - H t * Spread.cap R w < 0 := by
    dsimp only [P] at hn
    linarith only [hn,mul_nonneg hd h₀.1]
  obtain ⟨hw',hc⟩ := Spread.cap_minimum hf hR (hh t ht') hn' (fun z => by
    have h := hm z
    dsimp only [P] at h
    linarith only [h])
  have hq := hg t ht' w hw' hc
  have hd'' : HasDerivAt (fun y => d*y) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have hx := late_minimum (P := fun y => P (y,w)) hs hst ht'.2
    (((time_within hu hb hγ h₀ w).add hd''.hasDerivWithinAt).sub
      ((hd' t).mul_const (Spread.cap R w)).hasDerivWithinAt)
    (fun x hx => hmin (show (x,w) ∈ Icc s T ×ˢ S from ⟨hx,hw⟩))
  exact hq.not_ge ((sub_nonpos.mp hx).trans (mul_le_of_le_one_right hr (Spread.cap_le _ _)))

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
