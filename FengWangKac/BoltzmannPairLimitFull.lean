import FengWangKac.BoltzmannPairLimitExhaust
import FengWangKac.BoltzmannMatchingLimit

/-! # Dual dissipation inequality for the physical particle flow -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def window (b : Angular) (γ δ R : ℝ) := (cutoff b γ δ).below R

theorem bounded_window (hb : b.Folded) (hγ : VerySoft γ)
    (hδ : δ ∈ Ioc (0:ℝ) (π/2)) (R : ℝ) : ∃ K, (window b γ δ R).pair.Bounded K :=
  ⟨_, Rate.bounded_of_le (cutoff_frequency hb hγ.nonpos hδ.1 hδ.2)
    ((cutoff b γ δ).slice_le measurableSet_Iic)⟩

theorem physical (hf : LogSlice f c C a A L) (hg : Stationary g d C' a' A')
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (hJ : Test H M)
    (hδ : δ ∈ Ioc (0:ℝ) (π/2)) (R : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    let J := observable (window b γ δ R) H
    let Z := particles hf hb hγ
    IntervalIntegrable (fun r => mean (Z n r) J) volume s t ∧
      (∫ r in s..t, mean (Z n r) J) ≤ stationaryAt Z g n s - stationaryAt Z g n t := by
  intro J Z
  obtain ⟨K,hK⟩ := bounded_window hb hγ hδ R
  have hj := hJ.observable hK
  obtain ⟨p,hp⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  let X := hf.datum.truncated hn hb hγ.nonpos
  let Y := hf.datum.solution hn hb hγ.nonpos
  have hx (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun ε => X ε r) (𝓝[>] (0:ℝ)) (𝓝 (Y r)) :=
    strong_limit hn hb hγ.nonpos hr (hf.datum.initial n)
  obtain ⟨q,hq,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ((hx s hs).comp hp)).exists_seq_tendsto_ae
  have hq' := hp.comp hq.tendsto_atTop
  have he := entropy_tendsto (P := fun j => ⇑(X (p (q j)) s)) (F := ⇑(Y s))
    hg hf.bounds.upper_pos hf.bounds.decay
    (fun _ => hf.datum.truncated_law hn hb hγ.nonpos _ hs) ha
  let V := fun (m : ℕ) (r : ℝ) => mean (X (p (q m)) r) J
  have hm : ∀ᶠ m in atTop, IntervalIntegrable (V m) volume s t ∧
      (∫ r in s..t, V m r) ≤ normalizedEntropy (X (p (q m)) s) (tensorDensity g) -
        normalizedEntropy (X (p (q m)) t) (tensorDensity g) := by
    filter_upwards [hq'.eventually eventually_radius,
      hq'.eventually (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hδ.1))] with m hm hm'
    have hh := local_of_cutoff (X := X (p (q m)))
      (hf.datum.cutoff_solution hn hb hγ.nonpos hm)
    exact local_flow hf hg hn (cutoff_frequency hb hγ.nonpos hm.1 hm.2) hh hJ
      (cutoff_frequency hb hγ.nonpos hδ.1 hδ.2)
      (cutoff_mono b γ hm.1.le hm' (hδ.2.trans (by linarith [pi_pos]))) hs hst R
  obtain ⟨hi,hl⟩ := intervals (Y := V) (X := fun r => mean (Y r) J)
    (B := K * (M + (exp M + 1))/2) hst (hm.mono fun _ h => h.1)
    (Eventually.of_forall fun m r hr => by
      have hu := hf.datum.truncated_law hn hb hγ.nonpos (p (q m)) (hs.trans hr.1.le)
      exact mean_le hj hn hu.integrable (hu.bounds.mono fun _ h => h.1) hu.mass.le)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      (hf.datum.expectation_limit hn hb hγ.nonpos (hs.trans hr.1.le)
        (hj.statistic hn).measurable (hj.statistic hn).bound).comp hq')
  have ht := hs.trans hst
  have hF := (hf.datum.law hn hb hγ.nonpos ht).mass
  simp only [Z,stationaryAt,particles,dif_pos hn]
  refine ⟨hi,le_sub_comm.mp (entropy_strong_limit (Q := fun _ => tensorDensity g) hn
    ((hx t ht).comp hq') (ae_of_all _ fun _ => tendsto_const_nhds)
    hF (tensorDensity_mass_one hg.density.mass) (ae_of_all _ (tensorDensity_pos hg.density.pos))
    ?_ (he.sub hl)).2⟩
  filter_upwards [hm] with m h
  exact ⟨(hf.datum.truncated_law hn hb hγ.nonpos _ ht).entropy_reference hf.bounds.upper_pos
    hf.bounds.decay hg.density hg.bounds,le_sub_comm.mp h.2⟩

end Continuation.PairLimit
end FengWangKac.Boltzmann
