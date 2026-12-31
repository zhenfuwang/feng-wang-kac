import FengWangKac.BoltzmannMismatchLimit
import FengWangKac.BoltzmannMismatchGap

/-! # Fisher comparison with a positive multiple of the weighted mismatch -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Mismatch

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}

theorem tangent (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (h₁ : ContDiff ℝ 2 f) (h₂ : ContDiff ℝ 2 g)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : SphereGap (unfolded b) Λ) (hk : 0 < κ) (hd : γ^2+κ ≤ 4*Λ) (hr : 0 ≤ r) :
    r * (information f - information g) + κ * diss b γ f / 2 ≤ (L^2+6*L) * defect b γ f g r := by
  have h := to_datum hf h₁
  have ht := residual_test hf hg hb.folded hγ (potential_test h) r
  rw [contact h] at ht
  have hi := mul_le_mul_of_nonneg_left (sub_le_sub_left (support h (to_datum hg h₂))
    (information f)) hr
  linarith only [hi,ht,production h hb hγ hs hk hd]

theorem inequality (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : SphereGap (unfolded b) Λ) (hk : 0 < κ) (hd : γ^2+κ ≤ 4*Λ) (hr : 0 ≤ r) :
    r * (information f - information g) + κ * diss b γ f / 2 ≤
      ((4*L)^2+6*(4*L)) * defect b γ f g r := by
  obtain ⟨F,hF,h₁,hf'⟩ := approximation hf
  obtain ⟨G,hG,h₂,hg'⟩ := approximation hg
  have hi := (information_limit hF hf').sub (information_limit hG hg')
  have he := defect_limit hF hG hf' hg' hb.folded hγ r
  have hc := diss_limit hf.density hb.folded hγ hF hf'
  exact le_of_tendsto_of_tendsto' ((hi.const_mul r).add ((hc.const_mul κ).div_const 2)) (he.const_mul _)
    (fun n => tangent (hF n) (hG n) (h₁ n) (h₂ n) hb hγ hs hk hd hr)

theorem left_comparison (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hk : 0 < κ) (hd : γ^2+κ ≤ 4*Λ)
    (ht : t ∈ Ioc 0 T) (hj : HasDerivWithinAt J d (Icc 0 T) t)
    (hm : ∀ᶠ s in 𝓝[<] t, information (u s) + J s ≤ information (u t) + J t) :
    0 ≤ d - κ*diss b γ (u t)/2 := by
  have hr : Ico 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico (0:ℝ) t by simp)).mp
    (hj.mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  have he := (Approximation.residual hu hb.folded hγ ht).const_mul ((4*L)^2+6*(4*L))
  rw [mul_zero] at he
  have hl := (hh.sub_const (κ*diss b γ (u t)/2)).add he
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [Ico_mem_nhdsLT ht.1,hm] with s hs hh'
  have hp := sub_pos.mpr hs.2
  have hi := inequality (hu.slice t (Ioc_subset_Icc_self ht))
    (hu.slice s (hr hs)) hb hγ hg hk hd (inv_pos.mpr hp).le
  have ht' := mul_le_mul_of_nonneg_left (show J s - J t ≤ information (u t)-information (u s)
    by linarith only [hh']) (inv_pos.mpr hp).le
  rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub,← inv_mul_eq_div]
  linarith only [hi,ht']

theorem comparison (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hk : 0 < κ) (hd : γ^2+κ ≤ 4*Λ)
    (hj : ∀ t ∈ Icc 0 T, HasDerivWithinAt J (κ*diss b γ (u t)/2) (Icc 0 T) t) :
    AntitoneOn (fun t => information (u t) + J t) (Icc 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with he|hlt
  · rw [he]
  by_contra! hh
  change information (u s) + J s < information (u t) + J t at hh
  obtain ⟨ε,hε,he⟩ := exists_between (div_pos (sub_pos.mpr hh) (sub_pos.mpr hlt))
  have hε' := (lt_div_iff₀ (sub_pos.mpr hlt)).mp he
  have hc := (Approximation.information_continuous hu).mono (Icc_subset_Icc hs.1 ht.2)
  have hjc : ContinuousOn J (Icc 0 T) := fun x hx => (hj x hx).continuousWithinAt
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
    (hc.add ((hjc.mono (Icc_subset_Icc hs.1 ht.2)).sub
      ((continuousOn_const (c := ε)).mul continuousOn_id)))
  have hsr : s < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro h
    subst r
    have hz : information (u t) + (J t - ε*t) ≤ information (u s) + (J s - ε*s) :=
      hm (right_mem_Icc.mpr hlt.le)
    linarith only [hz,hε']
  have hr' : r ∈ Ioc 0 T := ⟨hs.1.trans_lt hsr,hr.2.trans ht.2⟩
  have hy := (hj r (Ioc_subset_Icc_self hr')).sub
    ((hasDerivWithinAt_id r (Icc 0 T)).const_mul ε)
  have hl := left_comparison hu hb hγ hg hk hd hr' hy (by
    filter_upwards [Ioo_mem_nhdsLT hsr] with x hx
    exact hm (show x ∈ Icc s t from ⟨hx.1.le,hx.2.le.trans hr.2⟩))
  linarith only [hl,hε]

end Mismatch
end Fisher
end FengWangKac.Boltzmann
