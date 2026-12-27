import FengWangKac.BoltzmannSampleCarre

/-! # The fixed thermal reference and the initial log-likelihood observable -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

def baseThermal := thermal 1 0

theorem baseThermal_density : PositiveDensity baseThermal :=
  thermal_density one_pos _

theorem baseThermal_equilibrium : Equilibrium baseThermal := thermal_equilibrium _ _

theorem baseThermal_bounds :
    TwoGaussians baseThermal (thermalScale 1) (thermalScale 1) (1/2) (1/2) := by
  refine ⟨thermalScale_pos one_pos,thermalScale_pos one_pos,by norm_num,by norm_num,?_,?_⟩
  all_goals intro v; simp [baseThermal,thermal]

def initialLog (f : Velocity → ℝ) (v : Velocity) :=
  logDensity f v - logDensity baseThermal v

theorem initialLog_delta (hf : PositiveDensity f) (p : Pair) (σ : Direction) :
    pairDelta (initialLog f) p σ = logIncrement f p σ := by
  have h₀ := pairDelta_log baseThermal_density p σ
  rw [logIncrement,baseThermal_equilibrium.ratio baseThermal_density,log_one] at h₀
  rw [← pairDelta_log hf]
  unfold initialLog pairDelta pairSum at *
  linarith only [h₀]

theorem SectorObservable.initial (hs : Sector S R) (hf : LogSlice f c C a A L) :
    SectorObservable S (sampleSum (initialLog f)) := by
  have h := baseThermal_bounds
  have hm := (continuous_thermal 1 0).measurable
  refine sample hs (hf.continuous.measurable.log.sub hm.log)
    ⟨max |log (gaussianFloor c A R)| |log C| +
      max |log (gaussianFloor (thermalScale 1) (1/2) R)| |log (thermalScale 1)|,?_⟩
  intro v hv
  exact (abs_sub _ _).trans (add_le_add
    (log_bound (hf.bounds.floor_pos R) ⟨hf.bounds.local_floor hv,hf.bounds.upper_const v⟩)
    (log_bound (h.floor_pos R) ⟨h.local_floor hv,h.upper_const v⟩))

theorem LogSlice.carre_initial (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (hγ : VerySoft γ) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (V : Configuration n) :
    carreMean W (sampleSum (initialLog f)) V ≤
      36*L^2*b.betaTwo * sampleMean (softMoment γ) V := by
  apply carre_sum hn V
  intro p
  simp only [initialLog_delta hf.density]
  exact hf.log_square_moment hγ hb hw p

theorem entropy_difference (hf : PositiveDensity f) (hi : EntropyPair F (tensorDensity f))
    (hj : EntropyPair F (tensorDensity baseThermal)) :
    normalizedEntropy F (tensorDensity f) =
      normalizedEntropy F (tensorDensity baseThermal) - expectation F (sampleMean (initialLog f)) := by
  have he (V : Configuration n) :
      F V * sampleSum (initialLog f) V = entropyDensity F (tensorDensity baseThermal) V -
        entropyDensity F (tensorDensity f) V := by
    by_cases hx : F V = 0
    · simp [entropyDensity,hx]
    rw [entropyDensity,entropyDensity,log_div hx (tensorDensity_pos baseThermal_density.pos _).ne',
      log_div hx (tensorDensity_pos hf.pos _).ne',log_tensor hf,log_tensor baseThermal_density]
    simp only [sampleSum,initialLog,logDensity,Finset.sum_sub_distrib]
    ring
  rw [sampleMean_eq,expectation]
  simp_rw [he]
  rw [integral_sub hj.integrable hi.integrable,normalizedEntropy,normalizedEntropy]
  ring

end FengWangKac.Boltzmann
