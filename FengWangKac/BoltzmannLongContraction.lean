import FengWangKac.BoltzmannLongDominated

/-! # Contraction of equilibrium entropy after removing both particle cutoffs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

theorem contraction (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (hg : Stationary g d M l D) (hs : 0 ≤ s) (hst : s ≤ t) :
    normalizedEntropy (hf.datum.solution hn hb hγ t) (tensorDensity g) ≤
      normalizedEntropy (hf.datum.solution hn hb hγ s) (tensorDensity g) := by
  obtain ⟨p,hp⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  let X := hf.datum.truncated hn hb hγ
  let Y := hf.datum.solution hn hb hγ
  have hx (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun ε => X ε r) (𝓝[>] (0:ℝ)) (𝓝 (Y r)) :=
    strong_limit hn hb hγ hr (hf.datum.initial n)
  obtain ⟨q,hq,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ((hx s hs).comp hp)).exists_seq_tendsto_ae
  have hq' := hp.comp hq.tendsto_atTop
  have he := entropy_tendsto (P := fun j => ⇑(X (p (q j)) s)) (F := ⇑(Y s))
    hg hf.bounds.upper_pos hf.bounds.decay
    (fun _ => hf.datum.truncated_law hn hb hγ _ hs) ha
  have ht := hs.trans hst
  have hi := (hf.datum.law hn hb hγ ht).mass
  refine (entropy_strong_limit (Q := fun _ => tensorDensity g) hn
    ((hx t ht).comp hq') (ae_of_all _ fun _ => tendsto_const_nhds)
    hi (tensorDensity_mass_one hg.density.mass) (ae_of_all _ (tensorDensity_pos hg.density.pos))
    ?_ he).2
  filter_upwards [hq'.eventually eventually_radius] with j hj
  exact ⟨(hf.datum.truncated_law hn hb hγ _ ht).entropy_reference hf.bounds.upper_pos
    hf.bounds.decay hg.density hg.bounds,cut_contraction hf hn hb hγ hj hg hs hst⟩

end LongTime

end FengWangKac.Boltzmann
