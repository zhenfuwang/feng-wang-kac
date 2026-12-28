import FengWangKac.BoltzmannFisherComparison
import FengWangKac.BoltzmannLongIntegrated

/-! # Monotonicity down to time zero without differentiating the solution there -/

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

theorem positive_time (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    AntitoneOn (fun t => information (u t)) (Ioo 0 T) := by
  intro s hs t ht hst
  have hsub : Icc s t ⊆ Ioo 0 T := fun _ hx => ⟨hs.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
  refine compare (H := fun x => information (u x)) hst ((continuous hu hq hb.folded hγ).mono hsub) ?_
  intro r hr
  have hr' := hsub (Ioc_subset_Icc_self hr)
  have hf := slice hu hq (Ioo_subset_Ioc_self hr')
  exact ⟨momentTest (potential (u r)) u,drift (potential (u r)) b γ u r,contact hf,
    fun _ hx => support hf (slice hu hq (Ioo_subset_Ioc_self (hsub hx))),
    test_derivative hu hq hb.folded hγ (potential_test hf) hr',production hf hb hγ hg hd⟩

theorem from_zero (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (hf : Datum (u 0) C' a' L') (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Ioc 0 T) :
    information (u t) - information (u 0) ≤ cost b C a L (L^2+6*L) * t := by
  have hg := slice hu hq ht
  have hp := potential_test hg
  rw [← contact hg]
  refine (sub_le_sub_left (support hg hf) _).trans ?_
  rw [(hp.equation hq hb hγ (Ioc_subset_Icc_self ht)).2]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := cost b C a L (L^2+6*L))
    ?_).trans_eq (by rw [sub_zero,abs_of_pos ht.1])
  intro r hr
  rw [uIoc_of_le ht.1.le] at hr
  exact drift_bound (hq.slice r ⟨hr.1.le,hr.2.trans ht.2⟩) hb hγ hp

theorem antitone (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (hf : Datum (u 0) C' a' L') (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    AntitoneOn (fun t => information (u t)) (Ico 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with he | hlt
  · rw [he]
  have ht' : t ∈ Ioo 0 T := ⟨hs.1.trans_lt hlt,ht.2⟩
  have hm := positive_time hu hq hb hγ hg hd
  rcases hs.1.eq_or_lt with he | hs'
  · subst s
    apply sub_nonpos.mp
    have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto (show Tendsto (fun r => cost b C a L (L^2+6*L) * r)
      (𝓝[>] 0) (𝓝 0) by simpa using h₀.const_mul (cost b C a L (L^2+6*L)))
    filter_upwards [Ioo_mem_nhdsGT ht'.1] with r hr
    have hr' : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    exact (sub_le_sub_right (hm hr' ht' hr.2.le) _).trans
      (from_zero hu hq hf hb.folded hγ (Ioo_subset_Ioc_self hr'))
  exact hm ⟨hs',hs.2⟩ ht' hst

end Fisher

end FengWangKac.Boltzmann
