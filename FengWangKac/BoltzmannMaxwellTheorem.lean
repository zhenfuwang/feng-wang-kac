import FengWangKac.BoltzmannEntropyRemoval
import FengWangKac.BoltzmannMaxwellSolution
import FengWangKac.BoltzmannUniformCutoff
import FengWangKac.BoltzmannRepresentative

/-! # The uniform Maxwell entropy theorem, including nonintegrable angular kernels -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem UniformEntropy.congr {X : ℝ → Configuration n → ℝ} {u' : ℝ → Velocity → ℝ}
    (h : UniformEntropy X u K) (he : ∀ t, 0 ≤ t → u t =ᵐ[volume] u' t) :
    UniformEntropy X u' K := by
  have ht (t : ℝ) (ht : 0 ≤ t) :
      normalizedEntropy (X t) (tensorDensity (u' t)) ≤ K/(n:ℝ) :=
    (tensor_entropy_congr (X t) (he t ht)).symm.le.trans (h.pointwise t ht)
  refine ⟨fun t h₀ => tensor_pair_congr (h.finite t h₀) (he t h₀),ht,
    csSup_le ⟨_,0,left_mem_Ici,rfl⟩ ?_⟩
  rintro _ ⟨t,h₀,rfl⟩
  exact ht t h₀

theorem MaxwellSolution.ae_unique {u' : ℝ → Velocity → ℝ}
    (h : MaxwellSolution b f u) (hb : b.Folded)
    (hs : MaxwellWeak b (fun t => velocityLaw (u' t)) M)
    (h₀ : velocityLaw (u' 0) = velocityLaw f)
    (hi : ∀ t, 0 ≤ t → AEMeasurable (u' t) volume ∧ 0 ≤ᵐ[volume] u' t) (ht : 0 ≤ t) :
    u t =ᵐ[volume] u' t := by
  have hp := h.density t ht
  have he := (withDensity_eq_iff_of_sigmaFinite hp.integrable.aemeasurable.ennreal_ofReal
    (hi t ht).1.ennreal_ofReal).mp (h.unique hb hs h₀ ht).symm
  filter_upwards [he,(hi t ht).2] with v hv hv'
  exact (ENNReal.ofReal_eq_ofReal_iff (hp.pos v).le hv').mp hv

/-- The constant is chosen before the input measure and the angular kernel.
The second moment of the angular kernel can be arbitrarily small or large. -/
theorem maxwell_molecules (ha : 0 < a) (hτ : 0 ≤ τ) (hs : τ < a/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ],
      ∀ h : LaplaceBound μ τ, ∀ {b : Angular}, ∀ hb : b.Folded,
      MaxwellSolution b (smear a μ) (maxwellDensity b a μ) ∧
      ∀ {n : ℕ}, ∀ hn : 2 ≤ n,
        let X := (h.datum ha hτ).solution hn hb (le_refl 0)
        UniformEntropy (fun t => X t) (maxwellDensity b a μ) K ∧
        ∀ {u : ℝ → Velocity → ℝ} {M : ℝ},
          MaxwellWeak b (fun t => velocityLaw (u t)) M →
          velocityLaw (u 0) = velocityLaw (smear a μ) →
          (∀ t, 0 ≤ t → AEMeasurable (u t) volume ∧ 0 ≤ᵐ[volume] u t) →
          UniformEntropy (fun t => X t) u K := by
  obtain ⟨K,hK,hc⟩ := uniform_cutoff_maxwell ha hτ hs
  refine ⟨K,hK,?_⟩
  intro μ _ h b hb
  have hw := maxwell_solution h ha hb
  refine ⟨hw,?_⟩
  intro n hn X
  have hu : UniformEntropy (fun t => X t) (maxwellDensity b a μ) K := by
    refine (h.datum ha hτ).uniform_maxwell_limit hn hb
      (U := fun ε => wildDensity (angleCut b ε) a μ) hw.density
      (fun t _ => maxwellDensity_limit h ha hb t) ?_
    intro ε he Y hy t ht
    exact hc h (angleCut_folded hb ε) he.cutoff hn hy (h.datum ha hτ).decay ht
  exact ⟨hu,fun h' h₀ hi => hu.congr fun _ ht => hw.ae_unique hb h' h₀ hi ht⟩

end FengWangKac.Boltzmann
