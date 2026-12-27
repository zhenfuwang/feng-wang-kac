import FengWangKac.BoltzmannCostLimit
import FengWangKac.BoltzmannParticleLaw

/-! # Passing uniform entropy estimates through strong limits of particle densities -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology

theorem entropy_strong_limit {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {P : ι → State n} {Q : ι → Configuration n → ℝ} {B : ι → ℝ} {b : ℝ}
    (hn : 2 ≤ n) (hx : Tendsto P l (𝓝 x))
    (hy : ∀ᵐ V ∂volume, Tendsto (fun i => Q i V) l (𝓝 (G V)))
    (hf : (∫ V, x V) = 1) (hg : (∫ V, G V) = 1) (hp : ∀ᵐ V ∂volume, 0 < G V)
    (hb : ∀ᶠ i in l, EntropyPair (P i) (Q i) ∧ normalizedEntropy (P i) (Q i) ≤ B i)
    (hl : Tendsto B l (𝓝 b)) :
    EntropyPair x G ∧ normalizedEntropy x G ≤ b := by
  obtain ⟨p,hp'⟩ := exists_seq_tendsto l
  obtain ⟨q,hq,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (hx.comp hp')).exists_seq_tendsto_ae
  have hs := hp'.comp hq.tendsto_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hs.eventually hb)
  have ht := hs.comp (tendsto_add_atTop_nat k)
  exact entropy_ae_limit (P := fun m => ⇑(P (p (q (m+k))))) (Q := fun m => Q (p (q (m+k))))
    hn (fun m => (hk _ (Nat.le_add_left k m)).1)
    (ha.mono fun _ h => h.comp (tendsto_add_atTop_nat k))
    (hy.mono fun _ h => h.comp ht) hf hg hp
    (fun m => (hk _ (Nat.le_add_left k m)).2) (hl.comp ht)

theorem flow_conserves (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ht : 0 ≤ t) (x : State n) :
    Conserves x ((particleForm hn hw).flow t x) :=
  fun _ hg => Form.conserved_inner (invariant_energy hn hw hg) ht x

namespace GaussianDatum

def boundedFlow (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (t : ℝ) : State n := (particleForm hn hw).flow t (hf.initial n)

theorem bounded_law (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (ht : 0 ≤ t) : ParticleLaw f C a (hf.boundedFlow hn hw t) :=
  hf.particle_law ((upper_envelope n C hf.decay).flow_mem hn hw ht (hf.initial_mem n))
    (flow_exchangeable hn hw ht (hf.initial_exchangeable n)) (flow_conserves hn hw ht _)

theorem portion_flow_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (t : ℝ) :
    Tendsto (fun m : ℕ => (particleForm hn hw).flow t (hf.portion m n)) atTop
      (𝓝 (hf.boundedFlow hn hw t)) :=
  (((particleForm hn hw).flow t).continuous.tendsto _).comp (hf.portion_limit hn)

end GaussianDatum
end FengWangKac.Boltzmann
