import FengWangKac.BoltzmannBoundedSector
import FengWangKac.BoltzmannLogGronwall

/-! # From a time-dependent production bound to the conditioned entropy inequality -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

/-- The coefficient includes a unit margin for the removable error of the reference law. -/
structure ProductionBudget (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T K : ℝ) (n : ℕ)
    (rate source : ℝ → ℝ) : Prop where
  coefficient : IntervalIntegrable rate volume 0 T
  forcing : IntervalIntegrable source volume 0 T
  margin : ∀ t ∈ Icc 0 T, 1 ≤ rate t
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ source t
  bound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ {ε : ℝ}, GoodCut b ε →
    ∀ {x : State n}, SectorLaw (lowEnergy K n) x → ∀ k : Fin n,
      production (cutoff b γ ε) x (u t) k ≤
        (rate t - 1)*entropyScale x (u t) + source t

theorem LogSlice.rate_le (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (he : GoodCut b ε)
    (hs : Sector S R) (hx : SectorLaw S x)
    (hd : densityCutError L C a γ b ε ≤ (n:ℝ)⁻¹*gaussianFloor c A R)
    (hp : production (cutoff b γ ε) x f k ≤ (B-1)*entropyScale x f + D) :
    entropyRate (cutoff b γ ε) x f (fun v => softQ b γ f v / f v) k ≤
      B * entropyScale x f + D := by
  have hh := hx.marginal_bound hs (P := fun v => projection (cutoff b γ ε) f v -
    softQ b γ f v / f v) (fun _ hv => hf.relative_error he hγ (by positivity) hd hv) k
  have hi : (n:ℝ)⁻¹ ≤ entropyScale x f :=
    le_add_of_nonneg_left (hx.entropy hs hf.density hf.bounds).entropy_nonneg
  unfold entropyRate
  linarith only [hp,(abs_le.mp hh).2,hi]

theorem ProductionBudget.balance (h : ProductionBudget b γ u T K n rate source)
    (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ) (hn : 2 ≤ n)
    (he : GoodCut b ε) (hx : SectorLaw (lowEnergy K n) x)
    (hd : densityCutError L C a γ b ε ≤ (n:ℝ)⁻¹*gaussianFloor c A (√(K*n)))
    (ht : t ∈ Icc 0 T) :
    let hw := (he.part hγ).bounded
    let y := (particleForm hn hw).flow t x
    entropyScale y (u t) ≤ (entropyScale x (u 0) + ∫ r in (0:ℝ)..t, source r) *
      exp (∫ r in (0:ℝ)..t, rate r) := by
  let hw := (he.part hγ).bounded
  let k : Fin n := ⟨0,by omega⟩
  let y r := (particleForm hn hw).flow r x
  let H r := entropyScale (y r) (u r)
  let J r := entropyRate (cutoff b γ ε) (y r) (freeze u T r)
    (fun v => softQ b γ (freeze u T r) v / freeze u T r v) k
  have hs := lowEnergy_sector K n
  obtain ⟨d,M,hh⟩ := hx.band
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hm : uIcc 0 t ⊆ uIcc 0 T := by rwa [uIcc_of_le ht.1,uIcc_of_le hu.time]
  have hi (r) (hr : r ∈ Icc 0 t) :=
    hs.entropy_balance hn hw (hu.reference he.folded hγ _) hh hx.symmetric
      le_rfl k le_rfl hr.1 (hsub hr).2
  have hz : H 0 = entropyScale x (u 0) := by simp [H,y,Form.flow_zero]
  dsimp only
  rw [← hz]
  refine forced_gronwall (y := H) (g := J) ht.1 ?_ (hi t (right_mem_Icc.mpr ht.1)).1
    (h.coefficient.mono_set hm) (h.forcing.mono_set hm)
    (fun r hr => zero_le_one.trans (h.margin r (hsub hr))) (fun r hr => h.nonneg r (hsub hr)) ?_ ?_
  · intro r hr
    have hf := hu.slice r (hsub hr)
    have hn' : 0 < n := by omega
    exact add_pos_of_nonneg_of_pos
      ((hx.flow hs hn hw hr.1).entropy hs hf.density hf.bounds).entropy_nonneg (by positivity)
  · intro r hr
    have heq := (hi r hr).2
    simp only [freeze_eq u (hsub hr),freeze_eq u (left_mem_Icc.mpr hu.time),Form.flow_zero] at heq
    rw [hz]
    unfold H entropyScale y J
    rw [heq]
    ring
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) h.bound] with r hr hp
  have hrt := hsub (Ioc_subset_Icc_self hr)
  have hx' := hx.flow hs hn hw hr.1.le
  dsimp only [J]
  rw [freeze_eq u hrt]
  exact (hu.slice r hrt).rate_le hγ he hs hx' hd (hp he hx' k)

end FengWangKac.Boltzmann
