import FengWangKac.BoltzmannMassCrossingBackground

/-! # Local propagation and cooling with an abstract condition on collision partners -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized
variable {Admissible : (Velocity → ℝ) → Prop}

def Propagates (Admissible : (Velocity → ℝ) → Prop) (b : Angular) (γ κ B ε ε₀ ε₁ : ℝ) (n n₁ : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄
    ⦃T a : ℝ⦄, S.Limit φ u → a ∈ Ioc (0:ℝ) (1/5) →
    (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) a B κ) →
    (∀ t ∈ Icc (0:ℝ) T, Admissible (u t)) →
    (∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁) →
    (∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ ε₁ n₁) →
    ∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) a, Light (u t) r κ ε n

def Supplies (Admissible : (Velocity → ℝ) → Prop) (m R : ℝ) : Prop :=
  ∀ ⦃f g : Velocity → ℝ⦄, Density g → f =ᵐ[volume] g → Admissible f → Reserve g m R

def CoolingFor (Ready : (Velocity → ℝ) → Prop) (b : Angular) (γ ν₀ κ B a₀ ε V : ℝ) (n : ℕ) : Prop :=
  ∀ ⦃T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, LogSolution b γ u T c C a A L →
    (∀ t ∈ Icc 0 T, Ready (u t) ∧ CriticalBand.Mass (u t) κ B ∧
      ∀ s ∈ Ioc (0:ℝ) a₀, Light (u t) s κ ε n) →
    ∀ t ∈ Ioc 0 T, ∀ v, u t v ≤ SharpCooling.upper ν₀ κ V t

/-- The partner hypothesis can change between the scheme limit and the
smooth slice, which agree almost everywhere. -/
structure GeneralPlan (Admissible Ready : (Velocity → ℝ) → Prop) (b : Angular)
    (γ₀ γ ν₀ κ U M a ε₀ V T₀ : ℝ) (n₁ : ℕ) : Prop where
  soft : VerySoft γ₀
  above : γ₀ ≤ γ
  angular : ν₀ < 1
  critical : κ ∈ Ico (2:ℝ) 3
  coefficient : 2 ≤ U
  supplies : ∀ ⦃f g : Velocity → ℝ⦄, Density g → f =ᵐ[volume] g → Admissible f → Ready g
  radius : a ∈ Ioc (0:ℝ) (1/5)
  mechanism : ∃ n : ℕ, ∃ ε ε₁ Y : ℝ, ε ≤ 1 ∧ 0 < ε₁ ∧ ε₀ ≤ ε₁/2 ∧ 1 ≤ Y ∧
    2^(n₁+1)*(2^(n₁+1)*M) ≤ Y*(ε₁*a^3) ∧
    SpatialStart.cost b (2*U) γ₀ a*T₀ ≤ min (a^3) (ε₁/2*a^3/Y^n₁) ∧
    Propagates Admissible b γ κ U ε ε₀ ε₁ n n₁ ∧
    CoolingFor Ready b γ ν₀ κ (128*U) a ε V n

abbrev Plan (Admissible : (Velocity → ℝ) → Prop) (b : Angular)
    (γ₀ γ ν₀ κ U m R M a ε₀ V T₀ : ℝ) (n₁ : ℕ) :=
  GeneralPlan Admissible (fun g => Reserve g m R) b γ₀ γ ν₀ κ U M a ε₀ V T₀ n₁

theorem GeneralPlan.control_from {Ready : (Velocity → ℝ) → Prop}
    (h : GeneralPlan Admissible Ready b γ₀ γ ν₀ κ U M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hlarge : CapMass.Growth f 0 (U-1) κ)
    (hsmall₀ : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁)
    (hres : ∀ s ∈ Icc (0:ℝ) T, Admissible (u s)) (ht' : T ≤ T₀)
    (hg : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2)
    (hm : ∀ s ∈ Icc (0:ℝ) T, Expected volume (Relaxation.weight (n₁+1) (u s)) M) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 U κ) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  obtain ⟨n,ε,ε₁,Y,hε,hε₁,he₁,hY,hy,hcost,hstep,hcool⟩ := h.mechanism
  have hU : 1 ≤ U := by linarith only [h.coefficient]
  have hK : 1 ≤ 2*U := by linarith
  have hκ := h.critical
  have ha := h.radius.1
  have hd : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have hmove (s) (hs : s ∈ Icc (0:ℝ) T) (r) (hr : a ≤ r) (x) :=
    (SpatialStart.variation hl hb h.angular hs.1 h.soft h.above hK
      (fun _ hz => hg _ (Icc_subset_Icc_right hs.2 hz)) ha hr x).trans
      (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left (hs.2.trans ht')
        (SpatialStart.cost_pos h.soft (Appendix.ClassicalUpgrade.firstMoment hb h.angular)
          hK ha).le).trans hcost))
  have hcoarse (s) (hs : s ∈ Icc (0:ℝ) T) : CapMass.Growth (u s) a U κ :=
    coarse_after hd ha hκ.2.le hlarge (fun r hr x =>
      (hmove s hs r hr x).trans (add_le_add le_rfl (min_le_left _ _)))
  have hent (s) (hs : s ∈ Icc (0:ℝ) T) : Light (u s) a κ ε₁ n₁ :=
    light_after (hl.density _ hs.1) ⟨ha,h.radius.2.trans (by norm_num)⟩ hκ.2.le hε₁ (hm s hs)
      hY hy (lighter ha hd le_rfl he₁ (hsmall₀ a (right_mem_Ioc.mpr ha)))
      (fun x => (hmove s hs a le_rfl x).trans (add_le_add le_rfl (min_le_right _ _)))
  have hsmall := hstep hl h.radius hcoarse hres hsmall₀ hent
  have hG := fun s hs => FarDecay.critical (hcoarse s hs) hU hε (hsmall s hs)
  refine ⟨hG,hcool hu ?_⟩
  intro s hs
  have hq := SharpCooling.density (hu.slice s hs)
  have heq := hl.agreement hu he hs
  have hball := CapMass.MorreyData.growth_congr (hG s hs) heq
  exact ⟨h.supplies hq heq (hres s hs),
    ⟨hq,by linarith,fun r hr x => hball.ball hq hU (by linarith only [hκ.1]) x r hr hr.le⟩,
    fun r hr => transfer_light heq (hsmall s hs r hr)⟩

theorem Plan.control_from (h : Plan Admissible b γ₀ γ ν₀ κ U m R M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hlarge : CapMass.Growth f 0 (U-1) κ)
    (hsmall₀ : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁)
    (hres : ∀ s ∈ Icc (0:ℝ) T, Admissible (u s)) (ht' : T ≤ T₀)
    (hg : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2)
    (hm : ∀ s ∈ Icc (0:ℝ) T, Expected volume (Relaxation.weight (n₁+1) (u s)) M) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 U κ) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s :=
  GeneralPlan.control_from h hl hu he hb hlarge hsmall₀ hres ht' hg hm

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
