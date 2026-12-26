import FengWangKac.KacFisherPropagationDirection
import FengWangKac.KacFisherPropagationFubini

/-!
# Total particle Fisher contraction in one implicit pair step

For the two colliding particles we add the center and relative estimates
and apply the parallelogram identity. Every other particle is handled by
a commuting derivative. The comparison is valid under every smooth
compact function of the total energy with nonnegative values.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation

variable {N : ℕ} {i j : Fin N} {s h : ℝ} {F G W : Configuration N → ℝ}

structure InvariantWeight (i j : Fin N) (W : Configuration N → ℝ) : Prop where
  continuous : Continuous W
  compact : HasCompactSupport W
  radial : ∀ V, Weight (slice i j W V)

theorem energy_weight (hij : i ≠ j) {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hp : ∀ y, 0 ≤ y → 0 ≤ ψ y) :
    InvariantWeight i j (ψ ∘ energy) :=
  ⟨(hs.comp contDiff_energy).continuous,hasCompactSupport_comp_energy hk,
    slice_energy_weight hij hs hk hp⟩

def average (W F : Configuration N → ℝ) := ∫ V, W V * F V

namespace InvariantWeight

theorem integrable (hw : InvariantWeight i j W) (hf : Continuous F) :
    Integrable (fun V => W V * F V) :=
  (hw.continuous.mul hf).integrable_of_hasCompactSupport hw.compact.mul_right

theorem compare (hw : InvariantWeight i j W) (hij : i ≠ j) (hf : Continuous F)
    (hg : Continuous G)
    (hle : ∀ V, avg (slice i j W V) (slice i j F V) ≤ avg (slice i j W V) (slice i j G V)) :
    average W F ≤ average W G :=
  integral_le_of_slice hij (hw.continuous.mul hf) hw.compact.mul_right
    (hw.continuous.mul hg) hw.compact.mul_right hle

theorem ext (hw : InvariantWeight i j W) (hij : i ≠ j) (hf : Continuous F)
    (hg : Continuous G)
    (he : ∀ V, avg (slice i j W V) (slice i j F V) = avg (slice i j W V) (slice i j G V)) :
    average W F = average W G :=
  le_antisymm (hw.compare hij hf hg (fun V => (he V).le))
    (hw.compare hij hg hf (fun V => (he V).ge))

theorem total (hw : InvariantWeight i j W) (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) :
    average W (totalCost F) = ∑ k, average W (cost (injectionAt k) F) := by
  simp only [average,totalCost,mul_sum]
  exact integral_finset_sum _ fun k _ => hw.integrable (cost_continuous _ hf hp)

theorem pair (hw : InvariantWeight i j W) (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) :
    average W (cost (parallel i j) F) + average W (cost (spread i j) F) =
      2 * (average W (cost (injectionAt i) F) + average W (cost (injectionAt j) F)) := by
  have hi (D) := hw.integrable (cost_continuous D hf hp)
  unfold average
  rw [← integral_add (hi _) (hi _),← integral_add (hi _) (hi _),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [← mul_add,cost_pair]
  ring

end InvariantWeight

namespace PairStep

variable (hstep : PairStep i j s h F G) (hij : i ≠ j) (hs : 0 < s) (hh : 0 ≤ h)
  (hw : InvariantWeight i j W) (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V)
  (hg : ContDiff ℝ ∞ G) (hq : ∀ V, 0 < G V)

include hstep hij hs hw hf hg in
theorem mass : average W G = average W F := by
  refine hw.ext hij hg.continuous hf.continuous fun V => ?_
  rw [← hstep V,avg_resolvent (hw.radial V) hs (slice_regular hg i j V)]

include hstep hij hs hh hw hf hp hg hq in
theorem external {D : Direction N} (hD : ∀ y, relative i j (D y) = 0) :
    average W (cost D G) ≤ average W (cost D F) := by
  refine hw.compare hij (cost_continuous _ hg hq) (cost_continuous _ hf hp) fun V => ?_
  have he : family s (h/2) (moving i j D G V) = moving i j D F V := funext fun y => hstep _
  have hx : ∀ c r, 0 < family s (h/2) (moving i j D G V) c r := by
    rw [he]
    exact fun _ _ => hp _
  have hm := external_contraction (hw.radial V) hs (show 0 ≤ h / 2 by positivity) (moving_smooth hg i j D V)
    hx 0
  rw [he,show externalFisher (moving i j D G V) 0 = slice i j (cost D G) V from
    funext (external_eq hg hq hD V),
    show externalFisher (moving i j D F V) 0 = slice i j (cost D F) V from
    funext (external_eq hf hp hD V)] at hm
  exact hm

include hstep hij hs hh hw hf hp hg hq in
theorem relative_cost (he : ∀ V, F (V ∘ Equiv.swap i j) = F V) :
    average W (cost (spread i j) G) ≤ average W (cost (spread i j) F) := by
  refine hw.compare hij (cost_continuous _ hg hq) (cost_continuous _ hf hp) fun V => ?_
  have hx : ∀ x, 0 < resolvent s (h/2) (slice i j G V) x := by
    rw [hstep V]
    exact fun _ => hp _
  have hy : ∀ x, resolvent s (h/2) (slice i j G V) (-x) =
      resolvent s (h/2) (slice i j G V) x := by
    intro x
    rw [hstep V,slice,replacePair_reflect hij,he,slice]
  have hm := fisher_resolvent (hw.radial V) hs (show 0 ≤ h / 2 by positivity) (slice_regular hg i j V) hx hy
  rw [hstep V,show fisher (slice i j G V) = slice i j (cost (spread i j) G) V from
    funext (fisher_slice hg hq i j V),
    show fisher (slice i j F V) = slice i j (cost (spread i j) F) V from
    funext (fisher_slice hf hp i j V)] at hm
  exact hm

include hstep hij hs hh hw hf hp hg hq in
theorem total_contraction (he : ∀ V, F (V ∘ Equiv.swap i j) = F V) :
    average W (totalCost G) ≤ average W (totalCost F) := by
  let T := (univ.erase i).erase j
  have ha := hstep.external hij hs hh hw hf hp hg hq (relative_parallel hij)
  have hb := hstep.relative_cost hij hs hh hw hf hp hg hq he
  have hc := add_le_add ha hb
  rw [hw.pair hg hq,hw.pair hf hp] at hc
  have hd : (∑ k ∈ T, average W (cost (injectionAt k) G)) ≤
      ∑ k ∈ T, average W (cost (injectionAt k) F) :=
    sum_le_sum fun k hk => hstep.external hij hs hh hw hf hp hg hq
      (relative_other (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)
  have hx (H : Configuration N → ℝ) :
      (∑ k, average W (cost (injectionAt k) H)) =
      (∑ k ∈ T, average W (cost (injectionAt k) H)) +
        average W (cost (injectionAt j) H) + average W (cost (injectionAt i) H) := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _
      (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
  rw [hw.total hg hq,hw.total hf hp,hx G,hx F]
  linarith only [hc,hd]

end PairStep
end FengWangKac.KacFisherPropagation
