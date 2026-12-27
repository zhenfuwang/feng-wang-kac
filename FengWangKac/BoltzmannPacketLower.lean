import FengWangKac.BoltzmannPacketTrade

/-! # A logarithmic lower bound from packet creation and two-point concentration -/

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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}

/-- Required estimates at one scale. The product law may vary with the population. -/
def Ready (f : Velocity → ℝ) (μ : Measure Velocity) (b : Angular) (γ α D R t : ℝ) : Prop :=
  ∃ P : Pattern R, ∃ d ∈ Icc (0:ℝ) D,
    α * intensity γ R ≤ d * P.inputMass f ∧
    (∫ v in P.marked, f v) ≤ t ∧
    (∀ᶠ ε in 𝓝[>] (0:ℝ), Creates (largeCut b γ ε) P.marked P.first P.second P.edge R d) ∧
    (μ.prod μ).real P.enlarged ≤ D * (t * intensity γ R)^2 / R^6

/-- The total entropy is allowed to be infinite. -/
def Lower (X : ∀ n, 2 ≤ n → ℝ → State n) (π₁ : ℕ → ℝ → Measure Velocity)
    (γ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ times : ℕ → ℝ, (∀ n, 0 < times n) ∧ Tendsto times atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
      times n ≤ (log n)^((6-γ)/2) * (n:ℝ)^((-7:ℝ)/8) ∧
      ∀ hn : 2 ≤ n, ENNReal.ofReal (c * log n ^ 3) ≤
        klDiv (ParticleFisher.law (X n hn (times n))) (law (π₁ n (times n)) n)

theorem packet_lower (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l K) (hα : 0 < α) (hD : 0 < D)
    (he : ∀ᶠ j in atTop, ∀ t ∈ window (scale j), ∀ n : ℕ, 2 ≤ n →
      IsProbabilityMeasure (π₁ n t) ∧ Ready f (π₁ n t) b γ α D (scale j) t) :
    Lower (fun _ hn => hf.datum.solution hn hb.folded hγ.nonpos) π₁ γ := by
  obtain ⟨B,hB⟩ := kernel_test
  let δ := fraction α D
  have hd := fraction_bounds hα hD
  refine ⟨_,lowerConstant_pos hα hD,observation γ δ,observation_pos γ hd.1,
    observation_zero hγ hd,?_⟩
  filter_upwards [index_top.eventually he,observation_window hγ hd,
    observation_power hγ hd.2,observation_refined hγ.nonpos hd.2,
    radius_top.eventually (gain_lower hγ hα B C a L D (largeFrequency b γ 1) b f)]
    with n hn ht hu hv hgain
  refine ⟨hu,hv,?_⟩
  intro hn₂
  let t := observation γ δ n
  obtain ⟨hμ,P,d,hd',hi,hm,hc,hp⟩ := hn t ht n hn₂
  have ht' := time_bounds ht
  haveI : IsProbabilityMeasure (π₁ n t) := hμ
  have hg := hgain t ht P d hd' hi
  have hlo := trade P hα hD hp hg (balance γ δ (by omega : 0 < n))
  exact (ENNReal.ofReal_le_ofReal hlo).trans
    (P.full_trade hf hn₂ hγ hb hB hc ⟨ht'.1.le,ht'.2⟩ hm)

theorem to_density (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hn : 0 < n)
    (h : ENNReal.ofReal r ≤ klDiv (ParticleFisher.law F) (law (velocityLaw f) n)) :
    r / (n:ℝ) ≤ normalizedEntropy F (tensorDensity f) := by
  obtain ⟨hk,ht⟩ := particle_kl hF
  rw [hf.tensor_law] at hk ht
  have hl : r ≤ (ENNReal.ofReal r).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hu := (hl.trans (ENNReal.toReal_mono hk h)).trans_eq ht
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm,← totalEntropy_eq hn]
  exact hu

end Packets

end FengWangKac.Boltzmann
