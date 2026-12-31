import FengWangKac.BoltzmannHSLlPeak
import FengWangKac.BoltzmannCriticalCorollary

/-! # From bounded stopped paths to global classical evolution with rates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


/-- A bound required only at the terminal point of every stopped solution. -/
def TerminalBound (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (M : ℝ) : Prop :=
  ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, LogSolution b γ u τ c C a A L →
    u 0 = f → ∀ y, u τ y ≤ M

theorem TerminalBound.global (h : TerminalBound b γ f M)
    (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    ∃ u, GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) ∧
      ∀ t ≥ 0, ∀ y, u t y ≤ M := by
  let B := max C M + 1
  have hC : C < B := (le_max_left C M).trans_lt (lt_add_one _)
  have hM : M < B := (le_max_right C M).trans_lt (lt_add_one _)
  have hex : ∀ T > 0, ∃ u c K s L', u 0 = f ∧ LogSolution b γ u T c K s (L+1) L' := by
    intro T hT
    obtain ⟨τ,ht,u,c,K,s,L',he,hu,hs⟩ := datum_stopped hf hb hγ hC hT
    have hτ : τ = T := ht.2.eq_or_lt.resolve_right fun hx =>
      no_contact hM (h hu he) (hs hx)
    subst τ
    exact ⟨u,c,K,s,L',he,hu⟩
  obtain ⟨u,h0,hu⟩ := glue hb.folded hγ hex
  refine ⟨u,ClassicalUpgrade.Third.global_classical hu.regular hγ hb,
    reference hu h0 hf hb hγ hg hd,?_⟩
  intro t ht
  obtain ⟨_,_,_,_,h'⟩ := hu t ht
  exact h h' h0

/-- Uniform in exponents and stopping times. Only the entry slice needs
to satisfy the entropy and amplitude tests. -/
theorem entropy_entry (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (w : Velocity) (f : Velocity → ℝ) (U : ℝ) :
    ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ C a L s c K r A B : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ q s c K r A B → q 0 = f →
      (∀ y, q s y ≤ U) → velocityEntropy (q s) (thermal T w) ≤ η →
      ∃ u, GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) ∧
        EqOn u q (Icc 0 s) ∧ ∀ t ≥ s, ∀ y, u t y < M := by
  obtain ⟨M,hM,η,hη,h⟩ := near_peak_data hb h₀ hT w f U
  refine ⟨M,hM,η,hη,?_⟩
  intro γ Λ C a L s c K r A B q hf hγ hge hg hd hq hq0 hi he
  have h' (u : ℝ → Velocity → ℝ) {τ c C a A L : ℝ} (hu : LogSolution b γ u τ c C a A L)
      (hu0 : u 0 = f) (hs : s ≤ τ) : ∀ y, u τ y < M := by
    have hs' : s ∈ Icc 0 τ := ⟨hq.time,hs⟩
    have heq := regular_unique (restrict_solution hu hs') hq hb.folded hγ
      (hu0.trans hq0.symm) (right_mem_Icc.mpr hq.time)
    exact h ⟨hge,hγ.2⟩ hg hd hu hu0 hs' (heq.symm ▸ hi) (heq.symm ▸ he)
      τ (right_mem_Icc.mpr hs)
  have hz : TerminalBound b γ f (max K M) := by
    intro τ c' C' a' A' L' u hu hu0 y
    rcases le_total s τ with hs|hs
    · exact (h' u hu hu0 hs y).le.trans (le_max_right _ _)
    have hs' : τ ∈ Icc 0 s := ⟨hu.time,hs⟩
    have heq := regular_unique hu (restrict_solution hq hs') hb.folded hγ
      (hu0.trans hq0.symm) (right_mem_Icc.mpr hu.time)
    have hr := hq.slice τ hs'
    rw [heq]
    exact ((hr.bounds.upper y).trans (bell_cap hr.bounds.upper_pos.le hr.bounds.decay.le y)).trans
      (le_max_left _ _)
  obtain ⟨u,hu,hc,_⟩ := hz.global hf hb hγ hg hd
  refine ⟨u,hu,hc,?_,?_⟩
  · obtain ⟨_,_,_,_,hu'⟩ := hc.solution s hq.time
    exact fun _ ht => regular_unique hu' hq hb.folded hγ (hc.initial.trans hq0.symm) ht
  intro t ht
  obtain ⟨_,_,_,_,hu'⟩ := hc.solution t (hq.time.trans ht)
  exact h' u hu' hc.initial ht

end Continuation.Damping
end FengWangKac.Boltzmann
