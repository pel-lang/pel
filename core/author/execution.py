import json
import shutil

import stack_plan
from verify import CONTRACT, OUTPUT, SCRIPTS, OpenCondition, Refused, Rejected, Session, digest, left_out

STATEMENT = ("symbol.txt", "reference.thy", "demands.thy")


class Execution(Session):
    classify = ()
    parameters = ()
    statement = "behavior"
    goal = "execution"
    scope = "execution"
    local_statement = True
    python_mode = "--serve-execution"

    def behavior(self, source):
        return self.compiler.render(STATEMENT, *self.classify, self.statement, source, OUTPUT, *self.parameters)

    def outline(self, source, folder):
        self.compiler.emit(folder, STATEMENT, *self.classify, self.statement, source, OUTPUT, *self.parameters)

    def arguments(self, source, image):
        return self.goal, source, OUTPUT, *self.parameters

    def generate(self, source, image, destination):
        names = (
            *CONTRACT, *SCRIPTS, "body.bin", "body.txt",
            "reasons.txt", "found.tsv", "origins.tsv", "search.txt",
        )
        self.compiler.emit(
            destination, names, *self.classify, *left_out(self.without, ""), *self.arguments(source, image)
        )
        _, reference, demands = self.behavior(source)
        if (destination / "reference.thy").read_bytes() != reference or (
            destination / "demands.thy"
        ).read_bytes() != demands:
            raise Rejected("the proof was produced for a different execution")
        if (destination / "body.bin").read_bytes() != image:
            raise Rejected("the execution proof needs the ordinary compiled image")
        lines = (destination / "search.txt").read_text().splitlines()
        work = [int(n) for n in lines[0].split()] if lines else [0, 0]
        return lambda _: False, work, []

    def selected(self, source, name):
        symbol, reference, demands = self.behavior(source)
        symbol = symbol.decode("ascii")
        if name and name != symbol:
            raise Rejected("the selected source names a different function")
        return dict(
            scope=self.scope, symbol=symbol, selected=digest(source),
            reference=digest(reference), demands=digest(demands),
        )

    def planned(self, source, name, required):
        plan = stack_plan.infer_selected(self.compiler, source, name)
        symbol = plan.contract.name
        if required is not None and plan.stack != required:
            raise Rejected(f"expected exactly {required} stack bytes for '{symbol}', found {plan.stack}")
        effective = self.choose(plan.source, symbol)
        if (effective != source) != plan.inferred:
            raise Rejected("stack planning changed the source inconsistently with the declared bound")
        report = self.selected(effective, symbol)
        report.update(
            selected=digest(source), effective=report["selected"],
            stack=dict(bytes=plan.stack, origin=plan.origin, pinned=required is not None),
        )
        return effective, plan.image, report

    def verify_execution(self, report, source, image, linked, bundle, checking):
        if checking:
            receipt = self.check(source, image, bundle, linked=linked)
        else:
            receipt = self.receive(source, bundle, image=image, linked=linked)
        return self.confirm_execution(report, image, bundle, checking, receipt)

    @staticmethod
    def confirm_execution(report, image, bundle, checking, receipt):
        expected = report.get("effective", report["selected"])
        if not receipt["OK"] or receipt["Input"] != expected or receipt["Image"] != digest(image):
            raise Rejected("the receipt differs from the selected source or image")
        if "stack" in report:
            stack = report["stack"]
            receipt.update(
                SelectedInput=report["selected"], StackBytes=stack["bytes"],
                StackOrigin=stack["origin"], StackPinned=stack["pinned"],
            )
            if checking and bundle is not None:
                (bundle / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        return receipt


class RetainedExecution(Execution):
    classify = ("--report-open",)

    def ordinary(self, source):
        image, = self.compiler.render(("body.bin",), *self.classify, "compile", source, OUTPUT)
        return image

    def placement(self, source, image):
        try:
            inputs, = self.compiler.render(("inputs.bin",), "placed-inputs", source, OUTPUT, image)
        except (OSError, Rejected):
            return None
        return digest(inputs) if inputs else None

    def arguments(self, source, image):
        if image == self.ordinary(source):
            return super().arguments(source, image)
        return "placed-execution", source, OUTPUT, image


class RepeatedCondition(OpenCondition):
    pass


class WatchedEntry:
    def __init__(self, scratch):
        self.bundle = scratch
        self.selection = self.inspected = None
        self.pending = self.previous = self.place = None
        self.layout = False

    def inspect(self, session, source, name):
        selected = digest(source)
        if self.selection != selected:
            try:
                report = session.selected(source, name)
                self.inspected = report, session.ordinary(source)
            except OpenCondition as error:
                self.selection, self.inspected = selected, str(error)
                raise
            self.selection = selected
        if isinstance(self.inspected, str):
            raise RepeatedCondition(self.inspected)
        report, image = self.inspected
        return report.copy(), image

    def prove(self, session, report, source, image, linked):
        key = report["selected"], digest(image)
        placed = image != self.inspected[1]
        if self.pending is not None:
            old, reason, inputs = self.pending
            if old == key:
                raise RepeatedCondition(reason)
            if placed and old[0] == key[0] and inputs is not None and session.placement(source, image) == inputs:
                self.pending = key, reason, inputs
                raise RepeatedCondition(reason)
        report["proof_reused"] = False
        if key == self.previous or self.layout and key[0] == self.previous[0]:
            try:
                receipt = self.place(source, linked, image)
            except Refused:
                if key == self.previous:
                    raise
            else:
                self.previous = key
                report["proof_reused"] = True
                return session.confirm_execution(report, image, self.bundle, False, receipt)
        self.previous = self.place = None
        self.layout = False
        if self.bundle.exists():
            shutil.rmtree(self.bundle)
        try:
            receipt = session.verify_execution(report, source, image, linked, self.bundle, True)
        except OpenCondition as error:
            self.pending = key, str(error), session.placement(source, image) if placed else None
            raise
        self.place = session.linked_execution(self.bundle, source, image)
        self.previous = key
        self.layout = receipt.get("Layout", False)
        self.pending = None
        return receipt
