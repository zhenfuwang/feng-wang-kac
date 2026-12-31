import FengWangKac.BoltzmannLargeTimeResult
import FengWangKac.BoltzmannTerminalAlternative

/-! # Entropy and marginal limits along every path to infinity -/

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
open Viscosity Partial Partial.Smoothing Terminal Appendix
variable {P : Scheme b γ f} {r₀ : ℕ}

variable {N : ι → ℕ} {τ₀ : ι → ℝ} {l₀ : Filter ι}

theorem TailSmall.tendsto {H : ℕ → ℝ → ℝ} (h : TailSmall H)
    (h₀ : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → 0 ≤ H n t)
    (hN : Tendsto N l₀ atTop) (ht : Tendsto τ₀ l₀ atTop) :
    Tendsto (fun i => H (N i) (τ₀ i)) l₀ (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T,hT,hh⟩ := h _ (half_pos hε)
  filter_upwards [hN.eventually hh,hN.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop T)] with i hi hn hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h₀ _ hn _ (zero_le_one.trans (hT.trans hs)))]
  exact (hi _ hs).trans_lt (half_lt_self hε)

theorem JointRelaxation.limit (h : JointRelaxation f Z u)
    (hN : Tendsto N l₀ atTop) (ht : Tendsto τ₀ l₀ atTop) :
    Tendsto (fun i => entropyAt Z u (N i) (τ₀ i)) l₀ (𝓝 0) ∧
    ∀ r, 0 < r → Tendsto (fun i => marginalDistance Z u r (N i) (τ₀ i)) l₀ (𝓝 0) := by
  refine ⟨h.entropy.tendsto (fun n hn t hs => (h.finite n hn t hs).entropy_nonneg) hN ht,?_⟩
  intro r hr
  refine (h.marginal r hr).tendsto ?_ hN ht
  intro n _ t _
  unfold marginalDistance
  split
  · exact integral_nonneg fun V => abs_nonneg _
  · exact le_rfl

/-- Joint chaos for the physical particle family with a global Fisher solution
selected from the initial data. Neither a moment estimate on the particle
system nor classical solvability on arbitrary time intervals is assumed. -/
theorem from_datum (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
      JointRelaxation f Z u := by
  intro Z
  obtain ⟨P⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,hP⟩ := P.limit_exists
  have hv := version_limit hP
  refine ⟨_,hv.fisher_solution,hv.relaxes hb,?_,joint hv hf hb hγ hg hd hc⟩
  intro n hn
  simp only [Z,particles,dif_pos hn]
  exact hf.slice.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos

end Late
end FengWangKac.Boltzmann
