import FengWangKac.BoltzmannJumpGapSelect

/-! # Uniform selection of almost collision-invariant particle laws -/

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

/-- The moment constant is independent of the requested discrepancy. The
observation horizon may depend on the discrepancy, and is uniform in N. -/
theorem selection (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    let Z := particles hf hb.folded hγ
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
      ∀ t : ℝ, T ≤ t → ∀ n : ℕ, 2 ≤ n → ∀ i j : Fin n, ∀ h : i ≠ j,
        ∃ s ∈ Ioc 0 t, (∫ V, bracket (V i) ^ (2+gain γ) * Z n s V) ≤ M ∧
          swing surfaceRate h (Z n s) ≤ ε := by
  intro Z
  obtain ⟨_,M,hM,ha⟩ := particles_average hf hb hν hγ hg hd
  refine ⟨M+2,by positivity,?_⟩
  intro ε hε
  obtain ⟨m,δ,hδ,hsmall⟩ := choose_small hb f γ hε
  let R := ((M+2)*expense b γ m f) / δ^2
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro t ht n hn i j h
  have ht₁ := (le_max_left _ _).trans ht
  have ht' := zero_lt_one.trans_le ht₁
  have h₂ := (div_le_iff₀ (by positivity : 0 < δ^2)).mp ((le_max_right _ R).trans ht)
  have hz (s : ℝ) (hs : s ∈ Ioc 0 t) :
      0 ≤ ∫ V, bracket (V i) ^ (2+gain γ) * Z n s V :=
    integral_nonneg_of_ae ((LongTime.law hf hb.folded hγ hn hs.1.le).bounds.mono fun V hV =>
      mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) hV.1)
  obtain ⟨s,hs,hm,hsw⟩ := select_pair (d := fun s => swing (observation b γ m) h (Z n s))
    (ha n hn i t ht₁) (observation_square hf hb.folded hγ hn h m ht'.le) hz ht' hM hδ h₂
  refine ⟨s,hs,hm,(unweighted_bound hf hb hν hγ hg hd hn hs.1.le h m).trans ?_⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsw
    (mul_nonneg zero_le_two (scaleUp_nn γ m)))).trans hsmall

end Late
end FengWangKac.Boltzmann
