import json

import stack_plan
from verify import CONTRACT, OUTPUT, SCRIPTS, Rejected, Session, digest

STATEMENT = ("symbol.txt", "reference.thy", "demands.thy")


class Execution(Session):
    local_statement = True
    python_mode = "--serve-execution"

    def behavior(self, source):
        return self.compiler.render(STATEMENT, "behavior", source, OUTPUT)

    def outline(self, source, folder):
        self.compiler.emit(folder, STATEMENT, "behavior", source, OUTPUT)

    def generate(self, source, image, destination):
        names = (
            *CONTRACT, *SCRIPTS, "body.bin", "body.txt",
            "reasons.txt", "found.tsv", "origins.tsv", "search.txt",
        )
        self.compiler.emit(destination, names, "execution", source, OUTPUT)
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
            scope="execution", symbol=symbol, selected=digest(source),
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
