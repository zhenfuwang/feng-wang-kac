import FengWangKac.BoltzmannSpreadContinuity

/-! # Pointwise time derivatives and joint continuity on positive time intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem time_derivative (h : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => u s v) (softQ b γ (u t) v) t := by
  obtain ⟨c,C,a,A,L,hu⟩ := h (t+1) (by linarith)
  have hc := collision_continuous hu hb hγ v
  have hi : IntervalIntegrable (fun s => softQ b γ (u s) v) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right (by linarith : t ≤ t+1))).intervalIntegrable_of_Icc ht.le
  have ho := hc.mono Ioo_subset_Icc_self
  have hx : t ∈ Ioo 0 (t+1) := ⟨ht,by linarith⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ho.stronglyMeasurableAtFilter isOpen_Ioo t hx)
    (ho.continuousAt (isOpen_Ioo.mem_nhds hx))
  refine (hd.const_add (u 0 v)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
  exact hu.equation v s (Ioo_subset_Icc_self hs)

theorem joint (h : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (hsT : s ≤ T) :
    ContinuousOn (Function.uncurry u) (Icc s T ×ˢ (univ : Set Velocity)) := by
  obtain ⟨c,C,a,A,L,hu⟩ := h T (hs.le.trans hsT)
  let D := densityBound L C a b.betaTwo
  have hi (v : Velocity) (t : ℝ) : t ∈ Icc s T →
      HasDerivWithinAt (fun r => u r v) (softQ b γ (u t) v) (Icc s T) t :=
    fun ht => (time_derivative h hb hγ (hs.trans_le ht.1) v).hasDerivWithinAt
  have hj (v : Velocity) (t : ℝ) (ht : t ∈ Icc s T) : ‖softQ b γ (u t) v‖ ≤ D := by
    rw [Real.norm_eq_abs]
    exact (hu.slice t ⟨hs.le.trans ht.1,ht.2⟩).collision_bound hb hγ v
  intro p hp
  have ht := (hu.slice _ ⟨hs.le.trans hp.1.1,hp.1.2⟩).continuous
  have hh : Continuous (fun z : ℝ × Velocity =>
      D * |z.1-p.1| + |u p.1 z.2 - u p.1 p.2|) :=
    (continuous_const.mul (continuous_fst.sub continuous_const).abs).add
      ((ht.comp continuous_snd).sub continuous_const).abs
  have he := hh.continuousWithinAt (x := p)
    (s := Icc s T ×ˢ (univ : Set Velocity)) |>.tendsto
  simp only [sub_self,abs_zero,mul_zero,add_zero] at he
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hg := (convex_Icc s T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (hi z.2) (hj z.2) hp.1 hz.1
  simp only [Real.norm_eq_abs] at hg ⊢
  exact (abs_sub_le (u z.1 z.2) (u p.1 z.2) (u p.1 p.2)).trans
    (add_le_add hg le_rfl)

end Spread

end FengWangKac.Boltzmann
