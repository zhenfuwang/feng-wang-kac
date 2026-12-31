import FengWangKac.BoltzmannDissipativeAdvance

/-! # Uniform entropic chaos from a dissipative comparison -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

variable {E₀ : ℕ → ℕ → ℝ → ℝ}

theorem events (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) (ht : s ≤ T)
    (he : Window (full b γ) u s T size J E₀) (hsz : Tendsto size atTop atTop)
    (hd : EntropyAt (fun n => particles hf P.base.folded P.soft n s) (u s) size)
    (E : ∀ n, Set (Configuration n)) (hm : ∀ n, MeasurableSet (E n))
    (hh : Fast size (fun n => ∫ V in E n, tensorDensity (u T) V)) :
    Tendsto (fun n => ∫ V in E n, particles hf P.base.folded P.soft n T V) atTop (𝓝 0) := by
  let X := fun n => particles hf P.base.folded P.soft n T
  have hi (n) (hn : 2 ≤ n) : Integrable (X n : Configuration n → ℝ) :=
    (LongTime.law hf P.base.folded P.soft hn (hs.trans ht)).integrable
  choose B₀ hB using fun n => event_probe (hm n) (hi n) (hp T (hs.trans ht))
  have hb := advance h hf hp hs ht he hsz hd B₀
    (hh.mono ((eventually_ge_atTop 2).mono fun n hn => ⟨(hB n hn).1,(hB n hn).2.1⟩))
  have hl := hb.sub fraction_limit
  have hu := hb.add fraction_limit
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hz := (hB n hn).2.2
    rw [Real.dist_eq,abs_le] at hz
    unfold X at hz
    linarith only [hz.1]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hz := (hB n hn).2.2
  rw [Real.dist_eq,abs_le] at hz
  exact sub_le_iff_le_add'.mp hz.2


theorem empirical (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) (ht : s ≤ T)
    (he : Window (full b γ) u s T size J E₀) (hsz : Tendsto size atTop atTop)
    (hsub : Sublinear size)
    (hd : EntropyAt (fun n => particles hf P.base.folded P.soft n s) (u s) size) :
    EmpiricalConvergence (fun n => particles hf P.base.folded P.soft n T) (u T) := by
  intro ψ hm hb ε hε
  exact events h hf hp hs ht he hsz hd
    (fun n => {V : Configuration n | ε ≤ |empiricalAverage ψ V - ∫ v, ψ v * u T v|})
    (fun n => measurableSet_le measurable_const
      (((continuous_empiricalAverage hm).sub continuous_const).abs.measurable))
    (empirical_fast hsub (hp T (hs.trans ht)) hm.measurable hb hε)

open Partial Partial.Smoothing

/-- Positive-time condition with an eventwise dissipative correction. -/
def Criterion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s T : ℝ, 0 < s → s < T → ∃ J E, Window (full b γ) u s T logSize J E

theorem chaos_from_starts (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : ∀ᵐ T ∂volume.restrict (Ioi (0:ℝ)), ∃ s ∈ Ioc 0 T, Solvable b γ f s ∧
      ∃ J E, Window (full b γ) (version P φ) s T logSize J E) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  apply (PairLimit.iff_empirical h hf hb hγ).mpr
  filter_upwards [he] with T hT
  obtain ⟨s,hs,hs',J,E,hJ⟩ := hT
  have hv := version_limit h
  have hp := fun t ht => version_density h (t := t) ht
  have hd := initial_budget h hf.slice hb hs.1.le hs'
  have hh := empirical hv hf.slice hp hs.1.le hs.2 hJ logSize_grows logSize_small hd
  exact PairLimit.empirical_congr (version_eq h (hs.1.le.trans hs.2)) hh

/-- Uniform entropic chaos from the positive tail of the adjusted statistic. -/
theorem chaos (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : Criterion b γ (version P φ)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  apply chaos_from_starts h hf hb hγ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  have ht : 0 < T := hT
  obtain ⟨s,hs,q,c',K,r,B,hi,hq,_⟩ := datum_stopped hf hb hγ (lt_add_one C) (half_pos ht)
  have hst := hs.2.trans_lt (half_lt_self ht)
  exact ⟨s,⟨hs.1,hst.le⟩,⟨q,c',K,r,L+1,B,hi,hq⟩,he s T hs.1 hst⟩

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
