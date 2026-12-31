import FengWangKac.BoltzmannTerminalSector
import FengWangKac.BoltzmannLongFixed

/-! # Particle entropy growth with no cutoffs and no regularity assumption on the limiting flow -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}

theorem entropy_limit {P : ℕ → Configuration n → ℝ}
    (hg : RegularSlice g a' m L') (hc : 0 < C) (ha : 0 < a)
    (hF : ∀ j, ParticleLaw f C a (P j))
    (hp : ∀ᵐ V ∂volume, Tendsto (fun j => P j V) atTop (𝓝 (F V))) :
    Tendsto (fun j => normalizedEntropy (P j) (tensorDensity g))
      atTop (𝓝 (normalizedEntropy F (tensorDensity g))) := by
  have hu := wider hg.bounds hc ha
  refine Tendsto.const_mul (n:ℝ)⁻¹ (tendsto_integral_of_dominated_convergence
    (entropyEnvelope _ _ _ _)
    (fun j => ((hF j).entropy_reference hc ha hg.density hg.bounds).integrable.aestronglyMeasurable)
    hu.envelope_integrable (fun j => envelope_bound hg.bounds hc ha (hF j)) ?_)
  exact hp.mono fun V hv => density_tendsto hv (tensorDensity_pos hg.density.pos V)

/-- This estimate costs a fixed amount per unit time per particle, even when the
nonlinear density has no available upper bound. -/
theorem entropy_growth (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hg : RegularSlice g a' m L') (hn : 2 ≤ n) (hs : 0 ≤ s) (hst : s ≤ t) :
    stationaryAt (particles hf hb hγ) g n t ≤ stationaryAt (particles hf hb hγ) g n s +
      (t - s) * (gainConstant m L' b.betaTwo / 2) := by
  simp only [stationaryAt,particles,dif_pos hn]
  obtain ⟨p,hp⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  let X := hf.datum.truncated hn hb hγ.nonpos
  let Y := hf.datum.solution hn hb hγ.nonpos
  have hx (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun ε => X ε r) (𝓝[>] (0:ℝ)) (𝓝 (Y r)) :=
    strong_limit hn hb hγ.nonpos hr (hf.datum.initial n)
  obtain ⟨q,hq,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ((hx s hs).comp hp)).exists_seq_tendsto_ae
  have hq' := hp.comp hq.tendsto_atTop
  have he := entropy_limit (P := fun j => ⇑(X (p (q j)) s)) (F := ⇑(Y s))
    hg hf.bounds.upper_pos hf.bounds.decay
    (fun _ => hf.datum.truncated_law hn hb hγ.nonpos _ hs) ha
  have ht := hs.trans hst
  have hi := (hf.datum.law hn hb hγ.nonpos ht).mass
  refine (entropy_strong_limit (Q := fun _ => tensorDensity g) hn
    ((hx t ht).comp hq') (ae_of_all _ fun _ => tendsto_const_nhds)
    hi (tensorDensity_mass_one hg.density.mass) (ae_of_all _ (tensorDensity_pos hg.density.pos))
    ?_ (he.add_const _)).2
  filter_upwards [hq'.eventually eventually_radius] with j hj
  have hh := local_of_cutoff (X := X (p (q j)))
    (hf.datum.cutoff_solution hn hb hγ.nonpos hj)
  exact ⟨(hf.datum.truncated_law hn hb hγ.nonpos _ ht).entropy_reference hf.bounds.upper_pos
    hf.bounds.decay hg.density hg.bounds,bounded_rate hg hf hb hγ (cutoff_le _ _ _)
      (cutoff_frequency hb hγ.nonpos hj.1 hj.2) hn hh hs hst⟩

end Continuation.Terminal
end FengWangKac.Boltzmann
