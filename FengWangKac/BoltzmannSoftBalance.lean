import FengWangKac.BoltzmannSoftProduction

/-! # Integrating the soft entropy inequality on invariant sectors -/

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

theorem SoftProduction.balance (hp : SoftProduction b γ a m L K) (hn : 2 ≤ n)
    (he : GoodCut b ε) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hK : 0 ≤ K)
    (hd : softBias a m L γ b ε ≤ (n:ℝ)⁻¹) (hu : SoftSolution b γ u T a m L)
    (hs : Sector S R) (hx : SectorLaw S x) (ht : t ∈ Icc 0 T) :
    let hw := cutoff_frequency he.folded hγ he.range.1 he.range.2
    let y := (particleForm hn hw).flow t x
    normalizedEntropy y (tensorDensity (u t))+(n:ℝ)⁻¹ ≤
      (normalizedEntropy x (tensorDensity (u 0))+(n:ℝ)⁻¹)*exp ((K+1)*t) := by
  let hw := cutoff_frequency he.folded hγ he.range.1 he.range.2
  let k : Fin n := ⟨0,by omega⟩
  let y r := (particleForm hn hw).flow r x
  let H r := normalizedEntropy (y r) (tensorDensity (u r))
  let J r := entropyRate (cutoff b γ ε) (y r) (freeze u T r)
    (fun v => softQ b γ (freeze u T r) v / freeze u T r v) k
  obtain ⟨d,M,hh⟩ := hx.band
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hi (r) (hr : r ∈ Icc 0 t) :=
    hs.entropy_balance hn hw (hu.reference he.folded hl hγ R) hh hx.symmetric
      le_rfl k le_rfl hr.1 (hsub hr).2
  refine integral_gronwall (y := fun r => H r+(n:ℝ)⁻¹) (g := J) ht.1
    (by positivity) (hi t (right_mem_Icc.mpr ht.1)).1 ?_ ?_ ?_
  · intro r hr
    have hf := hu.slice r (hsub hr)
    exact add_nonneg ((hx.flow hs hn hw hr.1).entropy hs hf.density hf.bounds).entropy_nonneg
      (by positivity)
  · intro r hr
    have hz : (∫ z in (0:ℝ)..r, J z) = H r - normalizedEntropy x (tensorDensity (u 0)) := by
      have heq := (hi r hr).2
      simp only [freeze_eq u (hsub hr),freeze_eq u (left_mem_Icc.mpr hu.time),
        Form.flow_zero] at heq
      exact heq
    rw [hz]
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hrt := hsub (Ioc_subset_Icc_self hr)
  dsimp only [J]
  rw [freeze_eq u hrt]
  exact hp.rate hn he hl hγ hd (hu.slice r hrt) hs (hx.flow hs hn hw hr.1.le) k

end FengWangKac.Boltzmann
