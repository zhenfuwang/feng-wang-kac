import FengWangKac.BoltzmannDynamicCutBalance

/-! # Transferring an endpoint lower bound to every sufficiently small cutoff -/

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

theorem comparison (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) (ht : 0 ≤ t) (hg : PositiveDensity g)
    (hb : TwoGaussians g c C a A)
    (he : EntropyPair ((particleForm hn hw).flow t (hf.low n)) (tensorDensity g))
    (hl : d/(n:ℝ) ≤ normalizedEntropy (hf.boundedFlow hn hw t) (tensorDensity g))
    (hd : r + tailError c C a A < d) :
    r/(n:ℝ) < entropyScale ((particleForm hn hw).flow t (hf.low n)) g := by
  have hu := (hf.bounded_comparison hn hw ht hg hb he).2
  have hn' : 0 < n := by omega
  have hc := div_lt_div_of_pos_right hd (by positivity : 0 < (n:ℝ))
  rw [add_div,div_eq_mul_inv (tailError _ _ _ _)] at hc
  have hx := mul_le_mul_of_nonneg_left (tail_exp_inv hn') hb.tailError_pos.le
  unfold entropyScale
  linarith only [hc,hx,hl,hu,show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity]

theorem eventually_entropy (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : 0 ≤ t)
    (hg : PositiveDensity g) (hu : TwoGaussians g c C a A)
    (hl : ENNReal.ofReal d ≤ klDiv (ParticleFisher.law (hf.solution hn hb hγ.nonpos t))
      (law (velocityLaw g) n)) (hr : r < d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      r/(n:ℝ) ≤ normalizedEntropy (hf.truncated hn hb hγ.nonpos ε t) (tensorDensity g) := by
  by_contra h
  obtain ⟨e,he,he'⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  let P := fun j => hf.truncated hn hb hγ.nonpos (e j) t
  have hx : Tendsto P atTop (𝓝 (hf.solution hn hb hγ.nonpos t)) :=
    (strong_limit hn hb hγ.nonpos ht (hf.initial n)).comp he
  have hi := (hf.law hn hb hγ.nonpos ht).mass
  have hp := entropy_strong_limit (Q := fun _ => tensorDensity g)
    (B := fun _ => r/(n:ℝ)) hn hx (ae_of_all _ fun _ => tendsto_const_nhds)
    hi (tensorDensity_mass_one hg.mass) (ae_of_all _ (tensorDensity_pos hg.pos))
    (Eventually.of_forall fun j => ⟨(hf.truncated_law hn hb hγ.nonpos (e j) ht).entropy_pair hg hu,
      (not_le.mp (he' j)).le⟩) tendsto_const_nhds
  have hn' : 0 < n := by omega
  exact (not_le_of_gt (div_lt_div_of_pos_right hr (by positivity : 0 < (n:ℝ))))
    ((to_density hg hp.1 hn' hl).trans hp.2)

theorem conditioned_lower (h : LogSolution b γ u T c C a A L)
    (hn : 2 ≤ n) (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Icc 0 T)
    (hl : ENNReal.ofReal d ≤ klDiv
      (ParticleFisher.law (h.initial.datum.solution hn hb hγ.nonpos t))
      (law (velocityLaw (u t)) n)) (hr : r + tailError c C a A < d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), r/(n:ℝ) <
      scaleAlong (cutPath h.initial.datum hn hb hγ ε) u t := by
  have hf := h.initial
  have hg := h.slice t ht
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  filter_upwards [eventually_good_cut hb,
    eventually_entropy hf.datum hn hb hγ ht.1 hg.density hg.bounds hl hs'] with ε he hε
  have hx := hf.datum.low_law hf.density hf.bounds hn
  have hz := hx.flow (lowEnergy_sector _ n) hn (he.part hγ).bounded ht.1
  rw [cutPath_eq _ hn hb hγ he]
  rw [GaussianDatum.truncated,regularized_eq hn hb hγ.nonpos he.range.1 he.range.2] at hε
  exact comparison hf.datum hn (he.part hγ).bounded ht.1 hg.density hg.bounds
    (hz.entropy (lowEnergy_sector _ n) hg.density hg.bounds) hε hs

end Packets.Dynamic

end FengWangKac.Boltzmann
