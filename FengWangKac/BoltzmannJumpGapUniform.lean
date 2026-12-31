import FengWangKac.BoltzmannJumpGapFrequency

/-! # A collision window approximates the full sphere uniformly in N and t -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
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

theorem frequency_mean (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (h : i ≠ j) (m : ℕ) :
    let F := ⇑(particles hf hb.folded hγ n t)
    (∫ V, ((excluded b γ m).particle h).frequency V * F V) ≤ shortfall f b m := by
  intro F
  have hl : ParticleLaw f C a F := LongTime.law hf hb.folded hγ hn ht
  have hp := (Rate.bounded_particle h (excluded_bounded b γ m)).frequency_integrable hl.integrable
  have he := pair_energy hf hl i j
  have hs : Expected volume ((nearSet i j m).indicator F) (width m^2 * Fisher.information f) := by
    refine ⟨hl.integrable.indicator (near_meas _ _ _),?_⟩
    rw [integral_indicator (near_meas _ _ _)]
    exact ParticleFI.close_pairs hf hb hν hγ hg hd hn ht h (width m)
  have ha : Expected volume F 1 := ⟨hl.integrable,hl.mass.le⟩
  have hu := (ha.scale (deficit_nn b m)).add (((he.scale (width_pos m).le).add hs).scale
    (show 0 ≤ surface.real univ from measureReal_nonneg))
  have hv := integral_mono_ae hp hu.integrable
    (hl.bounds.mono fun _ hV => frequency_total (F := F) hγ b h m hV.1)
  exact hv.trans (hu.le.trans_eq (by rw [mul_one]; rfl))

theorem unweighted_bound (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (h : i ≠ j) (m : ℕ) :
    let F := ⇑(particles hf hb.folded hγ n t)
    swing surfaceRate h F ≤ 2*shortfall f b m +
      2*scaleUp γ m*swing (observation b γ m) h F := by
  intro F
  have hl : ParticleLaw f C a F := LongTime.law hf hb.folded hγ hn ht
  refine le_trans (fee_comparison hb.folded hγ (width_range m) (m+1) (scaleUp_nn γ m)
    h hl.integrable (hl.bounds.mono fun _ hV => hV.1) hl.symmetric) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (frequency_mean hf hb hν hγ hg hd hn ht h m) zero_le_two) le_rfl

def expense (b : Angular) (γ : ℝ) (m : ℕ) (f : Velocity → ℝ) :=
  8*(1+frequencyBound b γ (width m))*Action.cost f

theorem observation_square (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (h : i ≠ j)
    (m : ℕ) (ht : 0 ≤ t) :
    Expected (volume.restrict (Ioc 0 t))
      (fun s => swing (observation b γ m) h (particles hf hb hγ n s)^2) (expense b γ m f) := by
  apply integrated_square hf hb hγ hn h
    (cutoff_frequency hb hγ.nonpos (width_pos m) (width_range m).2) _ _ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (width_pos m))] with ε he he'
  exact cutoff_mono b γ (le_of_lt he) he' ((width_range m).2.trans (by linarith [pi_pos]))

end Late
end FengWangKac.Boltzmann
