import FengWangKac.BoltzmannPredictStatic

/-! # From almost invariant particle laws to approach to equilibrium -/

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
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

def Sampling (f : Velocity → ℝ) (δ : ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ m : ℕ, 2 ≤ m ∧ ∀ n : ℕ,
    ∀ (F : Configuration n → ℝ) (C a : ℝ), ParticleLaw f C a F →
      MomentBound F δ M → SampleBound f F m ε

def TailSmall (H : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, T ≤ t → H n t ≤ ε

theorem moment_all (hz : Chain b γ f I Z) (hf : TwoGaussians f c C a A)
    (hn : 2 ≤ n) (ht : 0 ≤ t) (i : Fin n)
    (hh : (∫ V, bracket (V i)^(2+gain γ) * Z n t V) ≤ M) :
    MomentBound (Z n t) (gain γ) M := by
  obtain ⟨k,hk,hk'⟩ := choose_power hz.soft
  intro j
  have h₀ : marginalMean (Z n t) i (weight (gain γ)) ≤ M := by
    simp_rw [mul_comm _ (Z n t _)] at hh
    exact hh
  refine ⟨?_,(marginalMean_eq (hz.symmetric hn ht) j i _).trans_le h₀⟩
  have hi := (coordinate hz hf hk hk' hn ht j).integrable
  unfold weigh
  simp_rw [mul_comm (Z n t _)]
  exact hi

theorem size_threshold (hε : 0 < ε) (m : ℕ) (B D : ℝ) :
    ∀ᶠ n : ℕ in atTop, (B+m)*D ≤ n*(ε/2) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((B+m)*D / (ε/2)))] with n hn
  exact (div_le_iff₀ (half_pos hε)).mp hn

theorem equilibrium_of_sampling (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hs : Sampling f (gain γ)) :
    TailSmall (stationaryAt (particles hf hb.folded hγ) (equilibriumDensity f)) := by
  let Z := particles hf hb.folded hγ
  let I := √(Fisher.information f)
  have hz : Chain b γ f I Z := chain hf hb hν hγ hg hd
  obtain ⟨M,_,hsel⟩ := selection hf hb hν hγ hg hd
  obtain ⟨_,_,_,_,hG⟩ := thermal_stationary (heat_pos hf) (bulk f)
  intro ε hε
  obtain ⟨η,hη,B,_,D₁,_,hst⟩ := static_bound hf (gain_pos hγ) I M (half_pos hε)
  obtain ⟨m,hm,he⟩ := hs M η hη
  obtain ⟨T,hT,hsel'⟩ := hsel η hη
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop m,size_threshold hε m B D₁] with n hn hsz t ht
  have hn' := hm.trans hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  obtain ⟨s,hs,hM,hw⟩ := hsel' t ht n hn' i j h
  have hl := LongTime.law hf hb.folded hγ hn' hs.1.le
  have hu := moment_all hz hf.bounds hn' hs.1.le i hM
  have ha := hst m n hm hn _ hl.symmetric (hG.finite hf hb.folded hγ hn' hs.1.le)
    (hz.full_law hn' hs.1.le) hu (he n _ _ _ hl hu) i j h hw
  refine (stationary_mono hf hb.folded hγ hG hn' hs.1.le (hs.1.le.trans hs.2) hs.2).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))
  change (n:ℝ) * normalizedEntropy (Z n s) (tensorDensity (equilibriumDensity f)) ≤ n*ε
  refine ha.trans ?_
  linarith only [hsz]

end Late
end FengWangKac.Boltzmann
