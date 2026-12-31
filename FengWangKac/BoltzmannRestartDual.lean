import FengWangKac.BoltzmannRestartShift

/-! # Pairing the backward cutoff observable with the physical law at the restart time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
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
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

theorem dual (A : Form (State n)) (T s : ℝ) (x y : State n) :
    ⟪A.flow s x,A.flow (T-s) y⟫_ℝ = ⟪A.flow T x,y⟫_ℝ := by
  have hh (r : ℝ) : HasDerivAt (fun t => ⟪A.flow t x,A.flow (T-t) y⟫_ℝ) 0 r := by
    have hd := (A.derivative x r).inner ℝ ((A.derivative y (T-r)).scomp r
      ((hasDerivAt_const r T).sub (hasDerivAt_id' r)))
    simpa only [Function.comp_def,zero_sub,neg_smul,one_smul,neg_neg,
      inner_neg_left,A.symm,neg_add_cancel,add_neg_cancel] using hd
  have he := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) s T
  simpa only [sub_self,Form.flow_zero] using he

def read (P : Scheme b γ f) (B₀ : Fluctuation.Terminal n) (T s : ℝ) (j : ℕ) : State n :=
  if hn : 2 ≤ n then backward B₀ hn (approximate_bounded P.base.folded P.soft j) T s
  else 0

theorem read_subunit (P : Scheme b γ f) (B₀ : Fluctuation.Terminal n) (j : ℕ)
    (hn : 2 ≤ n) (ht : s ≤ T) : Subunit (read P B₀ T s j) := by
  rw [read,dif_pos hn]
  exact backward_subunit _ _ _ ht

theorem read_limit (P : Scheme b γ f) (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (B₀ : Fluctuation.Terminal n) (hs : 0 ≤ s) (ht : s ≤ T) :
    Tendsto (fun j => ⟪particles hf P.base.folded P.soft n s,read P B₀ T s j⟫_ℝ)
      atTop (𝓝 ⟪particles hf P.base.folded P.soft n T,B₀.test⟫_ℝ) := by
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun j => (fraction_range j).1⟩
  let g := fun {τ : ℝ} (t : 0 ≤ τ) (x : State n) => (strong_limit hn P.base.folded P.soft.nonpos t x).comp h₀
  have h₁ := (g hs (hf.datum.initial n)).inner (𝕜 := ℝ)
    (g (sub_nonneg.mpr ht) B₀.test)
  have h₂ := (g (hs.trans ht) (hf.datum.initial n)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := B₀.test))
  simp only [Function.comp_def,dual] at h₁
  have he := tendsto_nhds_unique h₁ h₂
  simp only [particles,dif_pos hn,GaussianDatum.solution,← he]
  refine ((tendsto_const_nhds (x := evolution hn P.base.folded P.soft.nonpos s
    (hf.datum.initial n))).inner (𝕜 := ℝ) (g (sub_nonneg.mpr ht) B₀.test)).congr
    (fun j => ?_)
  have he' := (fraction_range j).2.trans (by linarith [Real.two_le_pi] : (1:ℝ) ≤ π/2)
  rw [Function.comp_apply,regularized_eq hn P.base.folded P.soft.nonpos (fraction_range j).1 he',
    read,dif_pos hn]
  rfl

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
