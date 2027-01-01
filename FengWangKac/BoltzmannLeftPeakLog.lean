import FengWangKac.BoltzmannLeftPeakGlobal
import FengWangKac.BoltzmannLeftPeakStep

/-! # A left logarithmic subsequence characterizes regularity and detects loss of chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}

open Partial LogPeak

/-- A bounded subsequence of normalized truncations is enough.
The measurable majorant may depend on the terminal slice. -/
def LeftLog (u : ℝ → Velocity → ℝ) (A T : ℝ) : Prop :=
  ∃ s ∈ Ioo (0:ℝ) T, ∃ W₀ : ℝ → ℝ, Measurable W₀ ∧ (∀ y, 0 < W₀ y) ∧
    (∀ᵐ y ∂volume.restrict (Ioc s T), ∀ᵐ v, u y v ≤ W₀ y) ∧
    ¬ Tendsto (fun n : ℕ => (∫ y in Ioc s T, trunc A W₀ n y)/(n:ℝ)) atTop atTop

theorem left_of_regular (h : LocallyBounded u T) (ht : 0 < T) (A : ℝ) : LeftLog u A T := by
  obtain ⟨d,hd,M,hM,hh⟩ := h
  obtain ⟨s,hs,hs'⟩ := exists_between (show max 0 (T-d) < T from
    max_lt ht (sub_lt_self _ hd))
  refine ⟨s,⟨(max_lt_iff.mp hs).1,hs'⟩,fun _ => M,measurable_const,fun _ => hM,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    apply hh
    rw [mem_ball,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    linarith only [ht'.1,(max_lt_iff.mp hs).2]
  intro he
  let B := (T-s)*M^A
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (he.eventually (eventually_gt_atTop B))).exists
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hs'.le) (by positivity)
  apply hn'.not_ge
  refine (div_le_iff₀ (one_pos.trans_le hp)).mpr (le_trans ?_ (le_mul_of_one_le_right hu hp))
  simp only [trunc,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs'.le]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hs'.le)

theorem left_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    LeftLog u (-γ-2) T ↔ LocallyBounded u T := by
  refine ⟨?_,fun h => left_of_regular h ht _⟩
  rintro ⟨s,hs,W₀,hm,hw,hu,he⟩
  by_contra h
  exact he (divergence (by linarith only [hc,hb.exponent.1]) hs.2
    (singular hl hb hc ht h) hm hw hu)

theorem left_right (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    LeftLog u (-γ-2) T ↔ LogBound u (-γ-2) T := by
  rw [left_iff hl hb hc ht,Superlevel.log_at hl hb hc ht,regular_def ht]

theorem log_global (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > 0, LeftLog u (-γ-2) T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← global_iff hl hf hb hg hd hc]
  exact forall_congr' fun t => forall_congr' fun ht => by
    rw [left_iff hl hb hc ht,type_iff hl hb hc ht,not_not]

theorem log_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > 0, (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      LeftLog u (-γ-2) T) : UniformChaos (particles hf.slice hb.folded S.soft) u :=
  uniform_chaos hl hf hb hg hd hc fun T ht hp =>
    regular ((left_iff hl hb hc ht).mp (h T ht hp)) _

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
