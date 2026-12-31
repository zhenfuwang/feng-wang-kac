import FengWangKac.BoltzmannHSLwoBounds

/-! # The finite BBGKY hierarchy for physical Kac particle laws -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n}

def block (Z : ∀ n, ℝ → State n) (k n : ℕ) (t : ℝ) : Configuration k → ℝ :=
  if hk : k ≤ n then marginalDensity hk (Z n t) else 0

def expect (F G : Configuration n → ℝ) := ∫ V, G V * F V

/-- Particle inputs used in the hierarchy. The parameter I bounds the L² norm
of each score. -/
structure Chain (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (I : ℝ)
    (Z : ∀ n, ℝ → State n) : Prop where
  first : First b
  soft : VerySoft γ
  level : 0 ≤ I
  density : PositiveDensity f
  entropy : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → EntropyPair (Z n t) (tensorDensity f)
  fisher : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → ParticleFisherBound (Z n t) I
  equation : ∃ C a, ∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)

theorem chain (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    Chain b γ f₀ (√(Fisher.information f₀)) (particles hf hb.folded hγ) := by
  refine ⟨first_of_power hb hν,hγ,sqrt_nonneg _,hf.density,
    fun _ hn _ ht => (LongTime.law hf hb.folded hγ hn ht).entropy_pair hf.density hf.bounds,
    fun n _ _ ht => physical hf hb hν hγ hg hd n ht, C₀,a,fun n hn => ?_⟩
  simp only [particles,dif_pos hn]
  exact hf.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos

namespace Chain

variable (hz : Chain b γ f₀ I Z)

include hz

theorem symmetric (hn : 2 ≤ n) (ht : 0 ≤ t) : ExchangeableDensity (Z n t) := by
  obtain ⟨_,_,h⟩ := hz.equation
  exact ((h n hn).law _ ht).symmetric

theorem full_law (hn : 2 ≤ n) (ht : 0 ≤ t) : FisherLaw (Z n t) I := by
  have h := hz.entropy n hn t ht
  exact ⟨h.integrable_left,h.nonneg,h.mass,hz.level,hz.fisher n hn t ht⟩

theorem member (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    FisherLaw (block Z k n t) I := by
  rw [block,dif_pos hk]
  have h := hz.entropy n hn t ht
  have hm := h.marginal hz.density hk
  exact ⟨hm.integrable_left,hm.nonneg,hm.mass,hz.level,transfer hz.density h
    (hz.symmetric hn ht) hk (hz.fisher n hn t ht)⟩

theorem expect_select (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t)
    (ι : Fin k ↪ Fin n) (hp : Measurable P₀) :
    expect (Z n t) (P₀ ∘ select ι) = expect (block Z k n t) P₀ := by
  rw [block,dif_pos hk]
  exact (selection_test hz.density (hz.entropy n hn t ht) (hz.symmetric hn ht) hk ι hp).2

theorem action_select (hn : 2 ≤ n) (hk : k+1 ≤ n) (ht : 0 ≤ t)
    (ι : Fin k ↪ Fin n) (hp : Lip P₀ L) :
    action b γ (Z n t) (P₀ ∘ select ι) =
      drift (full b γ) n (block Z k n t) (block Z (k+1) n t) P₀ := by
  simp only [block,dif_pos hk,dif_pos (Nat.le_of_succ_le hk)]
  exact action_eq hz.density (hz.entropy n hn t ht) (hz.symmetric hn ht)
    (hz.full_law hn ht) hz.first hz.soft hk ι hp

theorem bbgky (hn : 2 ≤ n) (hk : k+1 ≤ n) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : ContDiff ℝ 2 P₀) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    IntervalIntegrable (fun r =>
      drift (full b γ) n (block Z k n r) (block Z (k+1) n r) P₀) volume s t ∧
    expect (block Z k n t) P₀ - expect (block Z k n s) P₀ =
      ∫ r in s..t, drift (full b γ) n (block Z k n r) (block Z (k+1) n r) P₀ := by
  obtain ⟨_,_,h⟩ := hz.equation
  let ι := Fin.castLEEmb (Nat.le_of_succ_le hk)
  have hc := hr.comp ((select_regular ι).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
  obtain ⟨hi,he⟩ := increment (h n hn) (fun _ => hz.full_law hn) hz.first hz.soft hs (hs.trans ht)
    hc (hl.pull ι) (fun V => hM (select ι V))
  have ha : (fun r => action b γ (Z n r) (P₀ ∘ select ι)) =ᵐ[volume.restrict (Ioc s t)]
      (fun r => drift (full b γ) n (block Z k n r) (block Z (k+1) n r) P₀) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with r hr'
    exact hz.action_select hn hk (hs.trans hr'.1.le) ι hl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hi ⊢
  rw [intervalIntegral.integral_of_le ht]
  rw [← hz.expect_select hn (Nat.le_of_succ_le hk) hs ι hl.cont.measurable,
    ← hz.expect_select hn (Nat.le_of_succ_le hk) (hs.trans ht) ι hl.cont.measurable,
    ← integral_congr_ae ha]
  rw [intervalIntegral.integral_of_le ht] at he
  exact ⟨hi.congr ha,he⟩

end Chain

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
