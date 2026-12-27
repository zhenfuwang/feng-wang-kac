import FengWangKac.BoltzmannEntropyUniqueness
import FengWangKac.BoltzmannModeratelySoft

/-! # Marginal bounds and uniqueness from the soft production estimate -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

variable {u' : ℝ → Velocity → ℝ} {T' a' m' L' K' : ℝ}

theorem SoftProduction.marginal {d : ℕ} (hp : SoftProduction b γ a m L K)
    (hb : b.Folded) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hK : 0 ≤ K)
    (hu : SoftSolution b γ u T a m L) (hn : 2 ≤ n) (ht : t ∈ Icc 0 T)
    (hd : 0 < d) (hdn : d ≤ n) :
    let y := hu.initial.datum.solution hn hb hγ t
    (∫ V, |marginalDensity hdn y V - tensorDensity (u t) V|) ≤
      √(2*d*((n:ℝ)⁻¹*(exp ((K+1)*t)-1))) := by
  have he := hp.entropy hn hb hl hγ hK hu ht
  exact ((hu.initial.datum.law hn hb hγ ht.1).symmetric.sharp_pinsker he.1
    (hu.slice t ht).density hd hdn).trans
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left he.2 (by positivity)))

theorem SoftProduction.unique (hp : SoftProduction b γ a m L K)
    (hp' : SoftProduction b γ a' m' L' K') (hb : b.Folded) (hl : -3 ≤ γ)
    (hγ : γ ≤ 0) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hu : SoftSolution b γ u T a m L) (hu' : SoftSolution b γ u' T' a' m' L')
    (h₀ : u 0 =ᵐ[volume] u' 0) (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 T') :
    u t = u' t := by
  have h := hu.slice t ht
  have h' := hu'.slice t ht'
  have he := Measure.eq_of_ae_eq h₀ hu.initial.continuous hu'.initial.continuous
  refine eq_of_common_entropies h.density h'.density h.continuous h'.continuous
    (exp ((K+1)*t)-1) (exp ((K'+1)*t)-1) ?_
  intro n hn
  have ha := hp.entropy hn hb hl hγ hK hu ht
  have hb' := hp'.entropy hn hb hl hγ hK' hu' ht'
  refine ⟨_,(hu.initial.datum.law hn hb hγ ht.1).symmetric,ha.1,ha.2,?_⟩
  have hx : hu.initial.datum.initial n = hu'.initial.datum.initial n := by
    apply Lp.ext
    exact (hu.initial.datum.initial_ae n).trans
      ((show tensorDensity (N := n) (u 0) =ᵐ[volume] tensorDensity (u' 0) by rw [he]).trans
        (hu'.initial.datum.initial_ae n).symm)
  unfold GaussianDatum.solution
  rw [hx]
  exact hb'

theorem moderately_soft_unique (hb : b.Folded) (hl : -2 ≤ γ) (hγ : γ ≤ 0)
    (hu : SoftSolution b γ u T a m L) (hu' : SoftSolution b γ u' T' a' m' L')
    (h₀ : u 0 =ᵐ[volume] u' 0) :
    EqOn u u' (Icc 0 (min T T')) := by
  intro t ht
  exact SoftProduction.unique (moderate_production b hl hγ a m L)
    (moderate_production b hl hγ a' m' L') hb (by linarith only [hl]) hγ
    (hu.initial.linear_pos b.second_pos zero_le_one).le
    (hu'.initial.linear_pos b.second_pos zero_le_one).le hu hu' h₀
    ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ ⟨ht.1,ht.2.trans (min_le_right _ _)⟩

end FengWangKac.Boltzmann
