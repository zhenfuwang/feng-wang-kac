import FengWangKac.BoltzmannDynamicExact

/-! # Transfer of a logarithmic lower bound to the matched entropy identity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

theorem bounded_congr (hf : GaussianDatum f C a) (hg : GaussianDatum g C' a')
    (he : f = g) (hn : 2 ≤ n) (hw : W.pair.Bounded K) (t : ℝ) :
    hf.boundedFlow hn hw t = hg.boundedFlow hn hw t := by
  subst g
  have hi : hf.initial n = hg.initial n := Lp.ext ((hf.initial_ae n).trans (hg.initial_ae n).symm)
  rw [GaussianDatum.boundedFlow,GaussianDatum.boundedFlow,hi]

theorem branch_lower (h : GaussianCurve u T c C a A) (hf : GaussianDatum f C' a')
    (he : u 0 = f) (hn : 2 ≤ n) (hw : W.pair.Bounded K) (ht : t ∈ Icc 0 T)
    (hl : ENNReal.ofReal d ≤ klDiv (ParticleFisher.law (hf.boundedFlow hn hw t))
      (law (velocityLaw (u t)) n)) (hr : r + tailError c C a A < d) :
    r/(n:ℝ) < scaleAlong (branch h hn hw) u t := by
  have hz := left_mem_Icc.mpr h.time
  have hg := h.datum hz
  rw [bounded_congr hf hg he.symm hn hw] at hl
  have hp := h.density t ht
  have hb := h.bounds t ht
  have hs := lowEnergy_sector (tailLevel C a) n
  have hx := (hg.low_law (h.density 0 hz) (h.bounds 0 hz) hn).flow hs hn hw ht.1
  exact comparison hg hn hw ht.1 hp hb (hx.entropy hs hp hb)
    (to_density hp ((hg.bounded_law hn hw ht.1).entropy_pair hp hb) (by omega) hl) hr

def MatchedViolation (h : GaussianCurve u T c C a A) (hw : W.pair.Bounded K) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ times : ℕ → ℝ, Tendsto times atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, times n ∈ Ioc 0 T ∧ times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
      ∀ hn : 2 ≤ n, ∀ k : Fin n, let X := branch h hn hw
        Exact n T (scaleAlong X u) (termAlong W X u k) ∧
        Violation n (times n) (cubic d n) (scaleAlong X u) (termAlong W X u k)

theorem matched_violation (h : GaussianCurve u T c C a A) (ht : 0 < T)
    (hs : SolvesCutoff W u T) (hf : GaussianDatum f C' a') (he : u 0 = f)
    (hw : W.pair.Bounded K) {curve : ℝ → Measure Velocity}
    (hc : ∀ t ∈ Icc 0 T, velocityLaw (u t) = curve t)
    (hl : Lower (fun _ hn => hf.boundedFlow hn hw) (fun _ => curve) γ) :
    MatchedViolation h hw := by
  obtain ⟨d,hd,times,hpos,htop,hy⟩ := hl
  refine ⟨d/4,by positivity,times,htop,?_⟩
  filter_upwards [hy,htop.eventually (Iic_mem_nhds ht),
    short_scales hd (le_refl 0) (tailError c C a A)] with n hn htn hb
  have hm : times n ∈ Ioc 0 T := ⟨hpos n,htn⟩
  refine ⟨hm,hn.1,fun hn' k => ?_⟩
  have hh := exact_branch h hs hn' hw k
  refine ⟨hh,hh.1.maximum hm le_rfl hb.1 (hb.2.2 _ hn.1) ?_⟩
  have hu := hn.2.2 hn'
  rw [← hc _ (Ioc_subset_Icc_self hm)] at hu
  rw [← mul_div_assoc]
  exact branch_lower h hf he hn' hw (Ioc_subset_Icc_self hm) hu hb.2.1

end Packets.Dynamic

end FengWangKac.Boltzmann
